"""Publish moderated logo revisions to OSS, and remove revoked revisions from OSS and CDN."""

import json
import logging
import os
import sqlite3
import time
from contextlib import closing
from threading import Thread
from urllib.error import HTTPError

import image_cdn
import public_storage


_BATCH = 12
_RETRY_SECONDS = 60
_LOG = logging.getLogger(__name__)
# The read must match the wall and the public logo handler, including legacy duplicates.
_APPROVED = """s.id = c.logo_id AND s.revision = c.revision AND s.state = 'approved'
               AND s.participant_duplicate = 0 AND s.png IS NOT NULL"""
PUBLISHED_URL = """CASE WHEN ? = (SELECT target FROM sponsor_cdn_target WHERE id=1)
                   THEN (SELECT c.url FROM sponsor_cdn_objects c WHERE
                         c.logo_id=sponsor_logos.id AND c.revision=sponsor_logos.revision) END"""


def enabled():
    return os.environ.get("GOLDBACH_UPLOADS_CDN") == "1"


def draining():
    return os.environ.get("GOLDBACH_UPLOADS_CDN") == "0" and os.environ.get("GOLDBACH_DRAIN_UPLOADS") == "1"


def setup(db):
    # A row is committed before any cloud write, so a restart can retry a PUT or remove its object.
    db.execute("""CREATE TABLE IF NOT EXISTS sponsor_cdn_objects (
                   logo_id INTEGER NOT NULL, revision INTEGER NOT NULL, url TEXT, retry_after INTEGER NOT NULL DEFAULT 0,
                   retiring INTEGER NOT NULL DEFAULT 0, uploaded INTEGER NOT NULL DEFAULT 0,
                   PRIMARY KEY (logo_id, revision))""")
    if "uploaded" not in {row[1] for row in db.execute("PRAGMA table_info(sponsor_cdn_objects)")}:
        db.execute("ALTER TABLE sponsor_cdn_objects ADD COLUMN uploaded INTEGER NOT NULL DEFAULT 0")
        # Older releases saved the URL after PUT. Re-check those copies before linking them.
        db.execute("UPDATE sponsor_cdn_objects SET uploaded=1, url=NULL WHERE url IS NOT NULL")
    db.execute("CREATE TABLE IF NOT EXISTS sponsor_cdn_target (id INTEGER PRIMARY KEY CHECK(id=1), target TEXT NOT NULL)")
    db.execute("""CREATE TABLE IF NOT EXISTS sponsor_cdn_imports (
                  logo_id INTEGER NOT NULL, revision INTEGER NOT NULL, PRIMARY KEY (logo_id, revision))""")


def display_url(ident, revision, prefix, published):
    # The active publisher owns its target and retirement ledger, including during a drain.
    if enabled() or draining():
        return published or f"{prefix}sponsors/logo/{ident}-{revision}.png"
    return image_cdn.logo_url(ident, revision, prefix)


def display_target():
    """A missing or different target always routes the page back through the local logo handler."""
    if not enabled():
        return None
    try:
        return json.dumps(public_storage.storage_target())
    except public_storage.StorageConfigError:
        return None


class TargetChanged(Exception):
    pass


def _pin_target(db):
    target = json.dumps(public_storage.storage_target())
    stored = db.execute("SELECT target FROM sponsor_cdn_target WHERE id=1").fetchone()
    if stored and stored[0] == target:
        return
    if db.execute("SELECT 1 FROM sponsor_cdn_objects LIMIT 1").fetchone():
        raise TargetChanged("Restore the original OSS bucket, region and CDN URL, then drain with "
                            "GOLDBACH_UPLOADS_CDN=0 and GOLDBACH_DRAIN_UPLOADS=1")
    with db:
        db.execute("INSERT OR REPLACE INTO sponsor_cdn_target(id, target) VALUES(1, ?)", (target,))


def _adopt_migrated(db):
    if public_storage.storage_target() != ("goldbach-web", "cn-beijing", image_cdn.ORIGIN):
        return
    revisions = [tuple(map(int, name.removesuffix(".png").split("-"))) for name in image_cdn.publication()[2]]
    if not revisions:
        return
    # An empty/partial database cannot take ownership of unrelated public objects.
    values = ",".join("(?,?)" for _ in revisions)
    known = db.execute(f"""WITH receipt(id, rev) AS (VALUES {values})
        SELECT r.id, r.rev FROM receipt r JOIN sponsor_logos s ON s.id=r.id
        WHERE (s.revision>r.rev OR (s.revision=r.rev AND s.state IN ('approved','withdrawn','rejected')))
        AND NOT EXISTS (SELECT 1 FROM sponsor_cdn_imports i WHERE i.logo_id=r.id AND i.revision=r.rev)""",
        [value for pair in revisions for value in pair]).fetchall()
    if known:
        with db:
            db.executemany("INSERT OR IGNORE INTO sponsor_cdn_objects(logo_id,revision,uploaded) VALUES(?,?,1)", known)
            db.executemany("INSERT INTO sponsor_cdn_imports(logo_id,revision) VALUES(?,?)", known)


def _retire(db, ident, revision, key, retiring):
    # A restart or a change back to normal mode must finish deletion before reusing this URL.
    if retiring != 2:  # Phase 2 records a successful deletion with the CDN refresh still outstanding.
        with db:
            db.execute("UPDATE sponsor_cdn_objects SET retiring=1, url=NULL WHERE logo_id=? AND revision=?", (ident, revision))
        public_storage.delete_object(key)
        with db:
            db.execute("UPDATE sponsor_cdn_objects SET retiring=2 WHERE logo_id=? AND revision=?", (ident, revision))
    public_storage.refresh_object(key)
    with db:
        db.execute("DELETE FROM sponsor_cdn_objects WHERE logo_id=? AND revision=?", (ident, revision))


def _sync_one(db, ident, revision, render, publish, drain):
    key = f"uploads/sponsors/{ident}-{revision}.png"
    retiring, uploaded, image, name = db.execute(f"""SELECT c.retiring, c.uploaded, s.png, s.name FROM sponsor_cdn_objects c
                                          LEFT JOIN sponsor_logos s ON {_APPROVED}
                                          WHERE c.logo_id=? AND c.revision=?""", (ident, revision)).fetchone()
    if retiring or image is None or drain:
        _retire(db, ident, revision, key, retiring)
        return
    if not publish:
        return
    url = public_storage.cdn_url(key)
    png, mime = render(image, hd=(name == "知乎科学"))
    if not uploaded:
        public_storage.put_object(key, png, mime, "public, max-age=60, s-maxage=300")
        with db:
            db.execute("UPDATE sponsor_cdn_objects SET uploaded=1 WHERE logo_id=? AND revision=?", (ident, revision))
    try:
        public_storage.verify_object(key, png, mime)
    except (HTTPError, ValueError) as error:
        if isinstance(error, ValueError) or error.code in (403, 404, 410):
            with db:
                db.execute("UPDATE sponsor_cdn_objects SET uploaded=0 WHERE logo_id=? AND revision=?", (ident, revision))
        raise
    # A moderator can withdraw the image while the network request is running.
    with db:
        saved = db.execute(f"""UPDATE sponsor_cdn_objects AS c SET url=?, retry_after=0
                               WHERE logo_id=? AND revision=? AND EXISTS (
                                 SELECT 1 FROM sponsor_logos s WHERE {_APPROVED})""",
                           (url, ident, revision)).rowcount
    if not saved:
        _retire(db, ident, revision, key, retiring)


def sync_batch(db_path, render):
    """Run a bounded batch across all service processes without locking the live DB during I/O."""
    with closing(sqlite3.connect(f"{db_path}.logo-sync", timeout=0)) as lock:
        # The second SQLite file is a process lock. The OS releases it if a publisher crashes.
        try:
            lock.execute("BEGIN IMMEDIATE")
        except sqlite3.OperationalError as error:
            if "locked" in str(error):
                return 0
            raise
        with closing(sqlite3.connect(db_path)) as db:
            publish, drain = enabled(), draining()
            if not (publish or drain) and not db.execute("SELECT 1 FROM sponsor_cdn_objects LIMIT 1").fetchone():
                return 0
            _pin_target(db)
            if publish or drain:
                _adopt_migrated(db)
            if publish:
                # Enroll both existing and newly approved revisions. An idle poll only reads.
                new = db.execute("""SELECT s.id, s.revision FROM sponsor_logos s
                                    WHERE s.state='approved' AND s.participant_duplicate=0
                                    AND s.png IS NOT NULL AND NOT EXISTS (
                                      SELECT 1 FROM sponsor_cdn_objects c
                                      WHERE c.logo_id=s.id AND c.revision=s.revision) LIMIT ?""",
                                 (_BATCH,)).fetchall()
                if new:
                    with db:
                        db.executemany("INSERT OR IGNORE INTO sponsor_cdn_objects(logo_id, revision) VALUES(?,?)", new)
            due = db.execute(f"""SELECT c.logo_id, c.revision FROM sponsor_cdn_objects c
                                 LEFT JOIN sponsor_logos s ON {_APPROVED}
                                 WHERE (c.retry_after <= ? OR (s.id IS NULL AND c.retiring=0))
                                 AND (s.id IS NULL OR c.retiring OR ? OR (? AND c.url IS NULL))
                                 ORDER BY s.id IS NOT NULL, c.logo_id, c.revision LIMIT ?""",
                             (int(time.time()), drain, publish, _BATCH)).fetchall()
            for ident, revision in due:
                try:
                    _sync_one(db, ident, revision, render, publish, drain)
                except Exception as error:
                    # Never log a signed request or SDK response carrying credential material.
                    _LOG.warning("CDN sync for logo %s revision %s will retry (%s)",
                                 ident, revision, type(error).__name__)
                    with db:
                        db.execute("UPDATE sponsor_cdn_objects SET retry_after=? WHERE logo_id=? AND revision=?",
                                   (int(time.time()) + _RETRY_SECONDS, ident, revision))
            return len(due)


def start_worker(db_path, render):
    if not (enabled() or draining()):
        with closing(sqlite3.connect(db_path)) as db:
            if not db.execute("SELECT 1 FROM sponsor_cdn_objects LIMIT 1").fetchone():
                return

    def run():
        while True:
            try:
                if sync_batch(db_path, render) == _BATCH:
                    continue
            except TargetChanged as error:
                _LOG.error("%s", error)
                time.sleep(_RETRY_SECONDS)
                continue
            except Exception as error:
                _LOG.warning("Logo CDN worker will retry (%s)", type(error).__name__)
            time.sleep(5)

    Thread(target=run, name="sponsor-cdn", daemon=True).start()
