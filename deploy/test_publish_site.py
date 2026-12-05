import os
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from deploy import publish_assets, publish_site as pub, site_assets


class WebsitePublisherTests(unittest.TestCase):
    def test_static_bundle_is_built_from_the_release_commit(self):
        sha = "1" * 40
        with tempfile.TemporaryDirectory() as tmp:
            store = Path(tmp)
            app = store / "live"

            def upload(staged, *, manifest_dir):
                self.assertEqual(manifest_dir, app / site_assets.MANIFEST_DIR)
                inputs = set(site_assets.PUBLIC_FILES) | {site_assets.qr.INVITES_FILE}
                self.assertEqual({p.name for p in staged.iterdir()}, inputs)
                for name in inputs:
                    self.assertEqual((staged / name).read_bytes(), (sha + name).encode())
                return {"objects": {"site.css": "assets/site/bundle/site.css"}}

            with patch.object(pub, "STORE", store), patch.object(pub, "APP", app), \
                    patch.object(pub, "blob", side_effect=lambda revision, name: (revision + name).encode()), \
                    patch.object(publish_assets, "publish_assets", side_effect=upload) as write, \
                    patch.dict(os.environ, GOLDBACH_CDN_BASE_URL="https://cdn.example.org"):
                self.assertEqual(pub.publish_release_assets(sha), "https://cdn.example.org/assets/site/bundle/site.css")
                write.assert_called_once()

    def test_preupload_runs_with_public_cdn_urls_disabled(self):
        with tempfile.TemporaryDirectory() as directory:
            app = Path(directory)
            with patch.dict(os.environ, GOLDBACH_PUBLISH_ASSETS="1", GOLDBACH_STATIC_CDN="0"), \
                    patch.object(pub, "APP", app), patch.object(pub, "STORE", app), \
                    patch.object(pub, "PENDING", app / "pending"), patch.object(pub, "CHECKPOINT", app / "checkpoint"), \
                    patch.object(pub, "publish_release_assets") as upload, patch.object(pub, "restart"):
                sha = "1" * 40
                pub.activate(sha, [])
                upload.assert_called_once_with(sha)

    def test_upload_failure_leaves_active_website_and_checkpoint_intact(self):
        sha = "1" * 40
        baseline = "0" * 40
        with tempfile.TemporaryDirectory() as tmp:
            app = Path(tmp) / "live"
            app.mkdir()
            target = app / "site.css"
            target.write_bytes(b"old")
            (app / pub.MARKER).write_text(baseline)
            checkpoint = Path(tmp) / "checkpoint"
            checkpoint.write_text(baseline)
            pending = Path(tmp) / "pending.json"
            with patch.dict(os.environ, GOLDBACH_STATIC_CDN="1"), patch.object(pub, "APP", app), \
                    patch.object(pub, "STORE", Path(tmp)), patch.object(pub, "CHECKPOINT", checkpoint), \
                    patch.object(pub, "PENDING", pending), patch.object(pub, "blob", side_effect=[b"old", b"new"]), \
                    patch.object(pub, "publish_release_assets", side_effect=RuntimeError("OSS offline")), \
                    patch.object(pub, "restart") as restart:
                with self.assertRaisesRegex(RuntimeError, "OSS offline"):
                    pub.activate(sha, ["site.css"])
                restart.assert_not_called()
            self.assertEqual(target.read_bytes(), b"old")
            self.assertEqual((app / pub.MARKER).read_text(), baseline)
            self.assertEqual(checkpoint.read_text(), baseline)
            self.assertFalse(pending.exists())

    def test_activation_rolls_back_if_a_site_reports_the_wrong_cdn_release(self):
        sha, baseline = "1" * 40, "0" * 40
        stylesheet = "https://cdn.example.org/assets/site/bundle/site.css"
        with tempfile.TemporaryDirectory() as directory:
            store = Path(directory)
            app = store / "live"
            app.mkdir()
            css, marker = app / "site.css", app / pub.MARKER
            checkpoint = store / "checkpoint"
            css.write_bytes(b"old")
            marker.write_text(baseline)
            checkpoint.write_text(baseline)
            mirror_stylesheet = None

            def health(url, timeout):
                address = stylesheet if url == pub.HEALTH[0] else mirror_stylesheet
                return io.BytesIO(json.dumps({"status": "ok", "site_revision": marker.read_text().strip(),
                                              "static_stylesheet_url": address}).encode())

            with patch.dict(os.environ, GOLDBACH_STATIC_CDN="1"), patch.object(pub, "APP", app), \
                    patch.object(pub, "STORE", store), patch.object(pub, "PENDING", store / "pending"), \
                    patch.object(pub, "CHECKPOINT", checkpoint), patch.object(pub.subprocess, "run"), \
                    patch.object(pub, "blob", side_effect=lambda rev, name: b"new" if rev == sha else b"old"), \
                    patch.object(pub, "publish_release_assets", return_value=stylesheet), \
                    patch.object(pub, "urlopen", side_effect=health), patch.object(pub.time, "sleep"):
                with self.assertRaisesRegex(RuntimeError, "Public health"):
                    pub.activate(sha, ["site.css"])
                self.assertEqual((css.read_bytes(), marker.read_text(), checkpoint.read_text()), (b"old", baseline, baseline))
                mirror_stylesheet = stylesheet
                pub.activate(sha, ["site.css"])
                self.assertEqual((css.read_bytes(), marker.read_text().strip(), checkpoint.read_text()), (b"new", sha, sha))

    def test_squash_hint_requires_verified_merge_and_ci(self):
        sha = "a" * 40
        pr = dict(merge_commit_sha=sha, merged_at="today",
                  base=dict(ref="main", repo=dict(full_name=pub.REPO)),
                  merged_by=dict(id=pub.OWNER_ID))
        with patch.dict(os.environ, {"GOLDBACH_SITE_CI": "jenkins", "GOLDBACH_SITE_RELEASE_MERGER_IDS": ""}), \
                patch.object(pub, "git", return_value=b"Change (#7440)\n"), \
                patch.object(pub, "jenkins_release") as ci:
            for result in (None, {"conclusion": "success"}):
                ci.return_value = result
                with patch.object(pub, "api", side_effect=[[], pr]) as api:
                    self.assertEqual(pub.verified(sha), result is not None)
                    api.assert_called_with("/pulls/7440")
                    ci.assert_called_with(sha)
            ci.reset_mock()
            for change in (dict(merge_commit_sha="b" * 40), dict(merged_at=None),
                           dict(base=dict(pr["base"], ref="dev")), dict(merged_by=dict(id=0))):
                with self.subTest(change=change), patch.object(pub, "api", side_effect=[[], dict(pr, **change)]):
                    with self.assertRaises(RuntimeError):
                        pub.verified(sha)
            ci.assert_not_called()
