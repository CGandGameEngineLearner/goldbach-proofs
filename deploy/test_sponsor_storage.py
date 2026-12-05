"""Exercise moderation transitions and retries with a local database and no cloud calls."""

import io
import os
import sqlite3
import sys
import tempfile
import threading
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sponsor_storage
import sponsors


class SponsorStorageTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / "logos.sqlite3"
        self.db = sqlite3.connect(self.path)
        self.addCleanup(self.db.close)
        sponsors.setup(self.db)

        logo = io.BytesIO()
        Image.new("RGB", (32, 32), "green").save(logo, format="PNG")
        self.png = logo.getvalue()
        self.db.execute("""INSERT INTO sponsor_logos(id, owner, name, png, submitted)
                           VALUES(1, 'owner', '知乎科学', ?, 0)""", (self.png,))
        self.db.commit()

        env = patch.dict(os.environ, GOLDBACH_UPLOADS_CDN="1", GOLDBACH_DRAIN_UPLOADS="0")
        env.start()
        self.addCleanup(env.stop)
        patcher = patch.object(sponsor_storage, "public_storage", autospec=True)
        self.cloud = patcher.start()
        self.addCleanup(patcher.stop)
        self.cloud.storage_target.return_value = ("goldbach-web", "cn-beijing", "https://static.example.org")
        self.cloud.cdn_url.side_effect = lambda key: f"https://static.example.org/{key}"
        self.key = "uploads/sponsors/1-1.png"

    def moderate(self, state):
        with self.db:
            self.db.execute("UPDATE sponsor_logos SET state=?, revision=revision+1 WHERE id=1", (state,))

    def run_worker(self):
        return sponsor_storage.sync_batch(self.path, sponsors.render_public_logo)

    def retry_now(self):
        with self.db:
            self.db.execute("UPDATE sponsor_cdn_objects SET retry_after=0")

    def test_read_only_migrated_revision_and_publisher_ownership(self):
        cdn = "https://static.goldbach.tech"
        with patch.dict(os.environ, {"GOLDBACH_IMAGE_CDN": "1"}, clear=True):
            self.assertNotIn(cdn, sponsors.wall(self.path, "en", ""))
            with self.db:
                self.db.execute("UPDATE sponsor_logos SET state='approved', revision=0 WHERE id=1")
            self.assertIn(cdn + "/uploads/sponsors/1-0.png", sponsors.wall(self.path, "en", ""))
            self.assertIn(cdn + "/uploads/sponsors/1-0.png", sponsors.coinitiator_lockup(self.path, "zh", "../"))
            with patch.dict(os.environ, GOLDBACH_UPLOADS_CDN="1"):
                self.assertNotIn(cdn, sponsors.wall(self.path, "en", ""))
            with patch.dict(os.environ, GOLDBACH_UPLOADS_CDN="0", GOLDBACH_DRAIN_UPLOADS="1"):
                self.assertNotIn(cdn, sponsors.wall(self.path, "en", ""))
            with patch.dict(os.environ, GOLDBACH_OSS_BUCKET="another-project"):
                self.assertIn("../sponsors/logo/1-0.png", sponsors.wall(self.path, "en", "../"))
            self.moderate("pending")
            self.assertNotIn("uploads/sponsors", sponsors.wall(self.path, "en", ""))
        self.cloud.put_object.assert_not_called()

    def test_only_current_approved_content_switches_to_cdn_after_success(self):
        self.assertEqual(self.run_worker(), 0)
        self.cloud.put_object.assert_not_called()
        self.moderate("approved")
        self.cloud.put_object.side_effect = OSError("offline")
        self.assertEqual(self.run_worker(), 1)
        self.assertIn("sponsors/logo/1-1.png", sponsors.wall(self.path, "en", ""))
        self.assertEqual(self.run_worker(), 0)
        self.retry_now()
        self.cloud.put_object.side_effect = None
        self.assertEqual(self.run_worker(), 1)
        key, payload, mime, cache = self.cloud.put_object.call_args.args
        self.assertEqual((key, mime), (self.key, "image/png"))
        self.assertTrue(payload.startswith(b"\x89PNG"))
        self.assertIn("max-age=60", cache)
        self.assertIn("https://static.example.org/" + key, sponsors.wall(self.path, "en", "../"))
        self.assertIn("https://static.example.org/" + key, sponsors.coinitiator_lockup(self.path, "zh", ""))
        self.assertEqual(self.run_worker(), 0)

    def test_edit_purge_retries_after_restart_even_with_uploads_disabled(self):
        self.moderate("approved")
        self.run_worker()
        self.moderate("pending")
        self.assertNotIn(self.key, sponsors.wall(self.path, "en", ""))
        with patch.dict(os.environ, GOLDBACH_UPLOADS_CDN="0"):
            self.cloud.refresh_object.side_effect = OSError("retry later")
            self.run_worker()
            self.cloud.delete_object.assert_called_once_with(self.key)
            self.cloud.refresh_object.assert_called_once_with(self.key)
            self.assertEqual(self.db.execute("SELECT COUNT(*) FROM sponsor_cdn_objects").fetchone()[0], 1)
            self.retry_now()
            self.cloud.refresh_object.side_effect = None
            self.run_worker()
            self.cloud.delete_object.assert_called_once_with(self.key)
            self.assertEqual(self.db.execute("SELECT COUNT(*) FROM sponsor_cdn_objects").fetchone()[0], 0)
            self.moderate("approved")
            self.assertEqual(self.run_worker(), 0)
            self.assertIn("sponsors/logo/1-3.png", sponsors.wall(self.path, "en", ""))
        self.run_worker()
        self.assertIn("https://static.example.org/uploads/sponsors/1-3.png", sponsors.wall(self.path, "en", ""))
        self.assertEqual(self.cloud.put_object.call_count, 2)

    def test_reconcile_only_migrated_revisions_known_to_this_database_and_target(self):
        receipt = ("bundle", {}, {"1-0.png", "17-2.png"})
        self.moderate("withdrawn")
        with patch.object(sponsor_storage.image_cdn, "publication", return_value=receipt):
            self.assertEqual(self.run_worker(), 0)
            self.cloud.delete_object.assert_not_called()
            self.cloud.storage_target.return_value = ("goldbach-web", "cn-beijing", sponsor_storage.image_cdn.ORIGIN)
            self.assertEqual(self.run_worker(), 1)
            self.cloud.delete_object.assert_called_once_with("uploads/sponsors/1-0.png")
            self.cloud.refresh_object.assert_called_once_with("uploads/sponsors/1-0.png")
            self.assertEqual(self.run_worker(), 0)
            self.cloud.put_object.assert_not_called()
            # Restoring more of a partial DB later must neither miss that record nor retire it twice.
            with self.db:
                self.db.execute("""INSERT INTO sponsor_logos(id, owner, name, state, revision, submitted)
                                   VALUES(17,'restored','old','withdrawn',2,0)""")
            self.assertEqual(self.run_worker(), 1)
            self.cloud.delete_object.assert_called_with("uploads/sponsors/17-2.png")
            self.assertEqual(self.run_worker(), 0)

    def test_upgrade_rechecks_preexisting_urls_without_resending_the_image(self):
        self.moderate("approved")
        with self.db:
            self.db.execute("DROP TABLE sponsor_cdn_objects")
            self.db.execute("""CREATE TABLE sponsor_cdn_objects (logo_id INTEGER, revision INTEGER, url TEXT,
                            retry_after INTEGER DEFAULT 0, retiring INTEGER DEFAULT 0, PRIMARY KEY(logo_id,revision))""")
            self.db.execute("INSERT INTO sponsor_cdn_objects VALUES(1,1,'https://old.invalid/image',0,0)")
            self.db.execute("INSERT INTO sponsor_cdn_target VALUES(1,?)", (sponsor_storage.display_target(),))
        sponsors.setup(self.db)
        self.assertIn("sponsors/logo/1-1.png", sponsors.wall(self.path, "en", ""))
        self.assertEqual(self.run_worker(), 1)
        self.cloud.put_object.assert_not_called()
        self.cloud.verify_object.assert_called_once()
        self.assertIn("https://static.example.org/" + self.key, sponsors.wall(self.path, "en", ""))

    def test_verification_error_does_not_delay_a_withdrawal(self):
        self.moderate("approved")
        self.cloud.verify_object.side_effect = TimeoutError("CDN unavailable")
        self.run_worker()
        self.assertEqual(self.run_worker(), 0)
        self.moderate("withdrawn")
        self.assertEqual(self.run_worker(), 1)
        self.cloud.delete_object.assert_called_once_with(self.key)
        self.cloud.refresh_object.assert_called_once_with(self.key)

    def test_withdrawal_during_put_is_retired_before_any_cdn_link_is_shown(self):
        started, finish = threading.Event(), threading.Event()

        def slow_put(*args):
            started.set()
            self.assertTrue(finish.wait(4))

        self.cloud.put_object.side_effect = slow_put
        self.moderate("approved")
        with ThreadPoolExecutor(max_workers=1) as pool:
            future = pool.submit(self.run_worker)
            self.assertTrue(started.wait(4))
            try:
                self.assertEqual(self.run_worker(), 0)
                self.moderate("withdrawn")
                self.assertNotIn(self.key, sponsors.wall(self.path, "en", ""))
            finally:
                finish.set()
            self.assertEqual(future.result(timeout=5), 1)

        self.cloud.put_object.assert_called_once()
        self.cloud.delete_object.assert_called_once_with(self.key)
        self.cloud.refresh_object.assert_called_once_with(self.key)
        self.assertEqual(self.db.execute("SELECT COUNT(*) FROM sponsor_cdn_objects").fetchone()[0], 0)

    def test_destination_change_uses_local_links_and_requires_drain_on_original_target(self):
        self.moderate("approved")
        self.run_worker()
        original = self.cloud.storage_target.return_value
        for new in (("other-bucket", *original[1:]), (*original[:2], "https://other.example.org")):
            self.cloud.storage_target.return_value = new
            self.assertIn("sponsors/logo/1-1.png", sponsors.wall(self.path, "en", ""))
            with self.assertRaises(sponsor_storage.TargetChanged):
                self.run_worker()
            with patch.dict(os.environ, GOLDBACH_UPLOADS_CDN="0"), self.assertRaises(sponsor_storage.TargetChanged):
                self.run_worker()
        self.cloud.delete_object.assert_not_called()
        self.cloud.storage_target.return_value = original
        with patch.dict(os.environ, GOLDBACH_UPLOADS_CDN="0", GOLDBACH_DRAIN_UPLOADS="1"):
            self.run_worker()
        self.cloud.delete_object.assert_called_once_with(self.key)
        self.cloud.refresh_object.assert_called_once_with(self.key)
        self.cloud.storage_target.return_value = ("other-bucket", *original[1:])
        self.assertEqual(self.run_worker(), 1)
        self.assertIn("https://static.example.org/" + self.key, sponsors.wall(self.path, "en", ""))

    def test_ordinary_rollback_preserves_approved_copies_and_existing_links(self):
        self.moderate("approved")
        self.run_worker()
        with patch.dict(os.environ, GOLDBACH_UPLOADS_CDN="0"):
            self.assertEqual(self.run_worker(), 0)
            self.assertIn('src="sponsors/logo/1-1.png"', sponsors.wall(self.path, "en", ""))
        with patch.dict(os.environ, GOLDBACH_DRAIN_UPLOADS="1"):
            self.assertEqual(self.run_worker(), 0)  # An enabled publisher never drains approved objects.
        self.assertIn("https://static.example.org/" + self.key, sponsors.wall(self.path, "en", ""))
        self.cloud.delete_object.assert_not_called()
        self.cloud.refresh_object.assert_not_called()
        self.cloud.put_object.assert_called_once()

    def test_interrupted_explicit_drain_completes_before_link_can_be_republished(self):
        self.moderate("approved")
        self.run_worker()
        with patch.dict(os.environ, GOLDBACH_UPLOADS_CDN="0", GOLDBACH_DRAIN_UPLOADS="1"):
            self.cloud.refresh_object.side_effect = OSError("retry later")
            self.run_worker()
        self.assertIn('src="sponsors/logo/1-1.png"', sponsors.wall(self.path, "en", ""))
        self.retry_now()
        self.cloud.refresh_object.side_effect = None
        self.run_worker()
        self.assertEqual(self.db.execute("SELECT COUNT(*) FROM sponsor_cdn_objects").fetchone()[0], 0)
        self.run_worker()
        self.assertIn("https://static.example.org/" + self.key, sponsors.wall(self.path, "en", ""))
