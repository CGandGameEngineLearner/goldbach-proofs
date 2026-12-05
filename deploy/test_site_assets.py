"""Check the public upload boundary, immutable releases, and default same-origin URLs."""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import types
import unittest
from contextlib import ExitStack, closing
from http.client import HTTPSConnection
from pathlib import Path
from unittest.mock import Mock, patch
from urllib.error import HTTPError
from urllib.parse import urljoin

from deploy import publish_assets, site_assets
from deploy.test_desk_scale import DeskServerTestCase


class MigratedImagePages(DeskServerTestCase):
    def setUp(self):
        self.enterContext(patch.dict(os.environ, GOLDBACH_IMAGE_CDN="1", GOLDBACH_STATIC_CDN="0",
                                     GOLDBACH_UPLOADS_CDN="0", GOLDBACH_DRAIN_UPLOADS="0",
                                     GOLDBACH_OSS_BUCKET="goldbach-web", GOLDBACH_CDN_BASE_URL="https://static.goldbach.tech"))
        super().setUp()

    def configure_catalogue(self, folder):
        for name in site_assets.PUBLIC_FILES:
            shutil.copy(Path(__file__).parent / name, folder)
        receipt = folder / "published-images.json"
        data = json.loads(receipt.read_text())
        data["files"]["discussion-wechat-qr.svg"] = "0" * 64
        receipt.write_text(json.dumps(data))

    def test_public_images_follow_current_release_and_request_origin(self):
        from deploy import image_cdn
        urls = image_cdn.published_assets()
        for host in ("www.goldbach.tech", "www.movan.tech"):
            with closing(HTTPSConnection("127.0.0.1", self.port, timeout=15, context=self.context)) as conn:
                conn.request("GET", "/?lang=zh", headers={"Host": host})
                reply = conn.getresponse()
                self.assertEqual(reply.status, 200)
                page = reply.read().decode()
            self.assertIn(f'href="{urls["goldbach-icon.svg"]}"', page)
            self.assertIn(f'src="{urls["discussion-qr.svg"]}"', page)
            self.assertIn('data-qr-style="wechat"', page)
            if host == "www.goldbach.tech":
                self.assertIn(f'data-brand-sprite="{urls["agent-icons.svg"]}"', page)
            else:
                self.assertIn('data-brand-sprite="agent-icons.svg?v=', page)


class SiteAssetsTests(unittest.TestCase):
    def test_local_web_preview_never_reconciles_a_restored_production_database(self):
        from tools import start_local

        creds = self.root / "credentials"
        creds.mkdir()
        (creds / "webhook").write_text("local-test")
        (self.root / "logs").mkdir()
        with patch.dict(os.environ, GOLDBACH_UPLOADS_CDN="1", OSS_ACCESS_KEY_ID="fixture",
                        OSS_ACCESS_KEY_SECRET="fixture", OSS_SESSION_TOKEN="fixture", GOLDBACH_OSS_ECS_ROLE="fixture"), \
                patch.object(start_local.ssl, "create_default_context", return_value=None), \
                patch.object(start_local.subprocess, "Popen", side_effect=RuntimeError("captured launch")) as launch:
            with self.assertRaisesRegex(RuntimeError, "captured launch"):
                start_local.serve(self.root, Path(sys.executable), True)
        self.assertIn(f"server.serve({start_local.PORT}, sync_logos=False)", launch.call_args.args[0][-1])
        for key in ("OSS_ACCESS_KEY_ID", "OSS_ACCESS_KEY_SECRET", "OSS_SESSION_TOKEN", "GOLDBACH_OSS_ECS_ROLE"):
            self.assertNotIn(key, launch.call_args.kwargs["env"])

    def test_local_launcher_uses_only_the_selected_publisher_credentials(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            config = folder / "target settings"
            config.write_text("GOLDBACH_OSS_BUCKET=project-bucket\n", encoding="utf-8")
            publisher = folder / "publisher settings"
            publisher.write_text("OSS_ACCESS_KEY_ID=publisher\nOSS_ACCESS_KEY_SECRET=test-only\n", encoding="utf-8")
            probe = folder / "check-env"
            probe.write_text(
                '#!/bin/sh\n[ "$GOLDBACH_OSS_BUCKET" = project-bucket ] && '
                '[ "$OSS_ACCESS_KEY_ID" = publisher ] && [ "$OSS_ACCESS_KEY_SECRET" = test-only ] && '
                '[ -z "${OSS_SESSION_TOKEN+x}" ] && [ -z "${GOLDBACH_OSS_ECS_ROLE+x}" ] && '
                '[ "$2" = --preview-dir ] && [ "$3" = "$GOLDBACH_PREVIEW_DIR" ] && [ "$4" = --dry-run ]\n',
                encoding="utf-8")
            probe.chmod(0o700)
            launcher = Path(publish_assets.__file__).with_name("upload-assets.sh")
            env = dict(os.environ, GOLDBACH_CDN_CONFIG=str(config), GOLDBACH_PUBLISHER_CONFIG=str(publisher),
                       GOLDBACH_PYTHON=str(probe), GOLDBACH_PREVIEW_DIR=str(folder / "HTML previews"),
                       OSS_SESSION_TOKEN="old-token", GOLDBACH_OSS_ECS_ROLE="old-role")
            result = subprocess.run(["bash", str(launcher), "--dry-run"], env=env, capture_output=True)
            self.assertEqual((result.returncode, result.stdout, result.stderr), (0, b"", b""))
            publisher.unlink()
            self.assertNotEqual(subprocess.run(["bash", str(launcher)], env=env, capture_output=True).returncode, 0)

    def setUp(self):
        context = ExitStack()
        self.addCleanup(context.close)
        self.root = Path(context.enter_context(tempfile.TemporaryDirectory()))
        self.env = {"GOLDBACH_OSS_BUCKET": "web-assets", "GOLDBACH_CDN_BASE_URL": "https://static.example.test"}
        context.enter_context(patch.dict(os.environ, self.env))
        self.cdn_url = lambda key: os.environ["GOLDBACH_CDN_BASE_URL"] + "/" + key
        self.client = types.ModuleType("deploy.public_storage")
        self.client.put_object = Mock()
        self.client.verify_object = Mock()
        self.client.cdn_url = self.cdn_url
        self.client.storage_target = lambda: (os.environ["GOLDBACH_OSS_BUCKET"], "cn-beijing",
                                              os.environ["GOLDBACH_CDN_BASE_URL"])
        context.enter_context(patch("deploy.public_storage", self.client, create=True))
        for name in site_assets.PUBLIC_FILES:
            (self.root / name).write_bytes(("bytes for " + name).encode())

    def test_cli_dry_run_only_includes_public_files_and_never_writes(self):
        for name in ("en.html", "gaps.json", "credentials", "server.py", "pending.png", "join.txt"):
            (self.root / name).write_text("private")
        script = Path(publish_assets.__file__)
        command = subprocess.run([sys.executable, "-B", str(script), "--root", str(self.root), "--dry-run"],
                                 check=True, capture_output=True, text=True, env={})
        result = json.loads(command.stdout)
        self.assertEqual(set(result["objects"]), set(site_assets.PUBLIC_FILES))
        self.assertTrue(result["dry_run"])
        self.assertFalse((self.root / site_assets.MANIFEST_DIR).exists())
        self.assertFalse(site_assets.published_urls(self.root, self.client))

    def test_publish_once_per_content_and_destination(self):
        initial = publish_assets.publish_assets(self.root)
        self.assertEqual(len(self.client.put_object.call_args_list), len(site_assets.PUBLIC_FILES))
        for call in self.client.put_object.call_args_list:
            key, contents, mime, cache = call.args
            name = key.rsplit("/", 1)[-1]
            self.assertEqual(key, f"assets/site/{initial['bundle']}/{name}")
            self.assertEqual(contents, (self.root / name).read_bytes())
            self.assertEqual(mime, site_assets.PUBLIC_FILES[name])
            self.assertIn("immutable", cache)
        published = site_assets.published_urls(self.root, self.client)
        self.assertEqual(published["site.css"], self.cdn_url(initial["objects"]["site.css"]))
        self.client.put_object.reset_mock()
        publish_assets.publish_assets(self.root)
        self.client.put_object.assert_not_called()
        old = (self.root / "site.css").read_bytes()
        (self.root / "site.css").write_text("new CSS")
        self.assertFalse(site_assets.published_urls(self.root, self.client))
        changed = publish_assets.publish_assets(self.root)
        self.assertNotEqual(changed["bundle"], initial["bundle"])
        (self.root / "site.css").write_bytes(old)
        self.assertEqual(site_assets.published_urls(self.root, self.client), published)
        with patch.dict(os.environ, GOLDBACH_OSS_BUCKET="different-bucket"):
            self.assertFalse(site_assets.published_urls(self.root, self.client))
            self.client.put_object.reset_mock()
            publish_assets.publish_assets(self.root)
            self.assertEqual(self.client.put_object.call_count, len(site_assets.PUBLIC_FILES))
        with patch.dict(os.environ, GOLDBACH_CDN_BASE_URL="https://elsewhere.example.test"):
            self.assertFalse(site_assets.published_urls(self.root, self.client))

    def test_preview_tracks_the_published_version_and_renders_on_cache_hits(self):
        previews = self.root / "HTML previews"
        latest = previews / "index.html"
        source = Path(site_assets.__file__).parent
        shutil.copy(source / "agent-icons.svg", self.root)
        template = self.root / "zh.html"
        shutil.copy(source / "zh.html", template)
        app_url = "http://localhost:18443/"
        with patch.dict(os.environ, GOLDBACH_PREVIEW_BASE_URL=app_url, OSS_ACCESS_KEY_SECRET="private-test-sentinel"):
            first = publish_assets.publish_assets(self.root, preview_dir=previews)
            archived = previews / f"index-{first['bundle']}.html"
            self.assertEqual(first["html"], {"latest": str(latest), "versioned": str(archived)})
            self.assertEqual(archived.read_bytes(), latest.read_bytes())
            page = latest.read_text(encoding="utf-8")
            self.assertIn(f'href="{self.cdn_url(first["objects"]["site.css"])}"', page)
            self.assertIn('id="agent-brand-sprite"', page)
            self.assertIn('src="data:image/svg+xml;base64,', page)
            self.assertIn(f'data-site-script="{app_url}site.js?v=', page)
            self.assertNotIn("<!-- hero community -->", page)
            self.assertNotIn("private-test-sentinel", page)
            self.assertEqual(self.client.put_object.call_count, len(site_assets.PUBLIC_FILES))

            latest.unlink()
            template.write_text(template.read_text(encoding="utf-8").replace("</title>", " · 新首页</title>"),
                                encoding="utf-8")
            self.client.put_object.reset_mock()
            publish_assets.publish_assets(self.root, preview_dir=previews)
            self.client.put_object.assert_not_called()
            first_html = archived.read_bytes()
            self.assertIn(" · 新首页</title>".encode(), first_html)
            self.assertEqual(latest.read_bytes(), first_html)

            (self.root / "site.css").write_text("body { color: red; }")
            next_release = publish_assets.publish_assets(self.root, preview_dir=previews)
            next_archive = Path(next_release["html"]["versioned"])
            self.assertNotEqual(next_archive, archived)
            self.assertEqual(archived.read_bytes(), first_html)
            self.assertEqual(latest.read_bytes(), next_archive.read_bytes())
            self.assertIn(self.cdn_url(next_release["objects"]["site.css"]).encode(), latest.read_bytes())
            self.assertEqual(set(previews.glob("*.html")), {latest, archived, next_archive})

    def test_current_invites_are_built_from_the_release_and_used_by_the_preview(self):
        source = Path(site_assets.__file__).parent
        shutil.copy(source / "agent-icons.svg", self.root)
        invites = self.root / site_assets.qr.INVITES_FILE
        shutil.copy(source / invites.name, invites)
        files = site_assets.read_files(self.root)
        for path in site_assets.qr.site_invites():
            self.assertEqual(files[path[1:]], site_assets.qr.qr_asset(path))
        first = site_assets.bundle_id(files)
        urls = json.loads(invites.read_bytes())
        urls["/discussion-qr.svg"] = "https://qm.qq.com/q/changed"
        invites.write_text(json.dumps(urls))
        result = publish_assets.publish_assets(self.root, preview_dir=self.root / "preview")
        self.assertNotEqual(result["bundle"], first)
        page = Path(result["html"]["latest"]).read_text()
        self.assertIn('src="' + self.cdn_url(result["objects"]["discussion-qr.svg"]) + '"', page)
        self.assertNotIn("data-qr-style=", page)
        self.assertNotIn(invites.name, result["objects"])

    def test_verify_before_activation_and_recheck_missing_objects_on_republish(self):
        self.client.verify_object.side_effect = ValueError("unexpected bytes")
        with self.assertRaises(ValueError):
            publish_assets.publish_assets(self.root, preview_dir=self.root / "preview")
        self.assertFalse((self.root / site_assets.MANIFEST_DIR).exists())
        self.assertFalse((self.root / "preview").exists())
        self.client.verify_object.side_effect = None
        result = publish_assets.publish_assets(self.root)
        key = result["objects"]["site.css"]
        missing = {key}
        def check(candidate, *args):
            if candidate in missing:
                missing.remove(candidate)
                raise HTTPError(self.cdn_url(candidate), 404, "missing", {}, None)
        self.client.put_object.reset_mock()
        self.client.verify_object.side_effect = check
        publish_assets.publish_assets(self.root)
        self.client.put_object.assert_called_once_with(key, (self.root / "site.css").read_bytes(), "text/css",
                                                       site_assets.CACHE_CONTROL)
        self.client.put_object.reset_mock()
        self.client.verify_object.side_effect = ValueError("wrong bytes")
        with self.assertRaises(ValueError):
            publish_assets.publish_assets(self.root)
        self.client.put_object.assert_not_called()

    def test_dry_run_and_failures_keep_the_last_preview(self):
        output = self.root / "preview"
        result = publish_assets.publish_assets(self.root, dry_run=True, preview_dir=output)
        self.assertNotIn("html", result)
        self.assertFalse(output.exists())
        output.mkdir()
        latest = output / "index.html"
        latest.write_bytes(b"previous preview")
        self.client.put_object.side_effect = RuntimeError("OSS unavailable")
        with self.assertRaisesRegex(RuntimeError, "OSS unavailable"):
            publish_assets.publish_assets(self.root, preview_dir=output)
        self.assertEqual(latest.read_bytes(), b"previous preview")
        self.assertEqual(list(output.iterdir()), [latest])

        self.client.put_object.side_effect = None
        with patch.object(publish_assets.subprocess, "check_output", side_effect=RuntimeError("render failed")):
            with self.assertRaisesRegex(RuntimeError, "render failed"):
                publish_assets.publish_assets(self.root, preview_dir=output)
        self.assertEqual(latest.read_bytes(), b"previous preview")
        self.assertEqual(list(output.iterdir()), [latest])

    def test_partial_failure_does_not_activate_and_retry_publishes_to_selected_directory(self):
        target = self.root / "live" / site_assets.MANIFEST_DIR
        self.client.put_object.side_effect = [None, RuntimeError("injected failure")]
        with self.assertRaises(RuntimeError):
            publish_assets.publish_assets(self.root, manifest_dir=target)
        self.assertFalse(target.exists())
        self.client.put_object.side_effect = None
        completed = publish_assets.publish_assets(self.root, manifest_dir=target)
        self.assertTrue((target / (completed["bundle"] + ".json")).is_file())
        self.assertFalse((self.root / site_assets.MANIFEST_DIR).exists())

    def test_symlink_and_corrupt_manifest_cannot_publish_or_activate(self):
        result = publish_assets.publish_assets(self.root)
        marker = self.root / site_assets.MANIFEST_DIR / (result["bundle"] + ".json")
        marker.write_bytes(b"not json")
        self.assertFalse(site_assets.published_urls(self.root, self.client))
        p = self.root / "discussion.js"
        p.unlink()
        (self.root / "unpublished").write_text("private")
        p.symlink_to("unpublished")
        self.client.put_object.reset_mock()
        with self.assertRaisesRegex(ValueError, "regular static asset"):
            publish_assets.publish_assets(self.root)
        self.client.put_object.assert_not_called()

    def test_only_versioned_public_links_change_for_both_entry_points(self):
        publish_assets.publish_assets(self.root)
        urls = site_assets.published_urls(self.root, self.client)
        for prefix in ("", "../", "../../", "/goldbach/"):
            page = (f'<link href="{prefix}site.css?v=affea001"><script src="{prefix}site.js?v=affea002" defer></script>'
                    f'<script src="{prefix}share-card.js"></script><img src="{prefix}goldbach-icon.svg">'
                    f'<img src="{prefix}discussion-qr.svg"><div data-brand-sprite="{prefix}agent-icons.svg"></div>'
                    '<form action="/auth/zhihu/sponsors/upload"></form><a href="api/task">task</a>'
                    '<img src="https://elsewhere.test/site.js"><img src="/private/stage-results.png">')
            body = site_assets.rewrite_page(page, urls, prefix)
            self.assertIn(f'href="{urls["site.css"]}"', body)
            self.assertIn(f'src="{urls["site.js"]}" data-site-script="{prefix}site.js?v=affea002" defer', body)
            self.assertIn(f'src="{urls["share-card.js"]}" data-site-script="{prefix}share-card.js"', body)
            self.assertIn(f'src="{urls["goldbach-icon.svg"]}"', body)
            for unchanged in (f'{prefix}discussion-qr.svg', f'data-brand-sprite="{prefix}agent-icons.svg"',
                              'action="/auth/zhihu/sponsors/upload"', 'href="api/task"', 'https://elsewhere.test/site.js',
                              '/private/stage-results.png'):
                self.assertIn(unchanged, body)
            self.assertEqual(site_assets.rewrite_page(page, {}, prefix), page)


class PublishedAssetPagesTest(DeskServerTestCase):
    def setUp(self):
        self.enterContext(patch.dict(os.environ, GOLDBACH_STATIC_CDN="1", GOLDBACH_IMAGE_CDN="1",
                                     GOLDBACH_OSS_BUCKET="goldbach-web", GOLDBACH_OSS_ENDPOINT="oss-cn-beijing.aliyuncs.com",
                                     GOLDBACH_CDN_BASE_URL="https://static.goldbach.tech"))
        super().setUp()

    def configure_catalogue(self, folder):
        from deploy import public_storage
        for name in site_assets.PUBLIC_FILES:
            shutil.copy(Path(__file__).parent / name, folder / name)
        with patch.object(public_storage, "put_object"), patch.object(public_storage, "verify_object"):
            self.bundle = publish_assets.publish_assets(folder)["bundle"]

    def test_pages_load_published_qr_and_preserve_app_routes_on_each_origin(self):
        cdn = f"https://static.goldbach.tech/assets/site/{self.bundle}/"
        self.assertEqual(self.request("/health")["static_stylesheet_url"], cdn + "site.css")
        for origin in ("https://www.goldbach.tech/", "https://www.movan.tech/goldbach/"):
            for path, back in (("", ""), ("problems/", "../"), ("problems/quadratic-primes/", "../../")):
                page = self.request("/" + path + "?lang=en", text=True)
                self.assertIn(f'href="{cdn}site.css"', page)
                self.assertIn(f'src="{cdn}theme.js"', page)
                if path != "problems/":
                    local_script = self.get_script_base(page, "site.js")
                    self.assertEqual(urljoin(origin + path, local_script).split("?")[0], origin + "site.js")
                    self.assertRegex(page, f'data-brand-sprite="{back}agent-icons.svg\\?v=[a-f0-9]+')
                    if not path:
                        self.assertIn(f'src="{cdn}discussion-qr.svg"', page)
                        self.assertNotIn("data-qr-style=", page)
            # /goldbach/ is stripped by nginx before passing the request to Python.
            self.assertEqual(urljoin(origin + "problems/", "../auth/zhihu"), origin + "auth/zhihu")
        for host in ("www.goldbach.tech", "www.movan.tech"):
            with closing(HTTPSConnection("127.0.0.1", self.port, timeout=15, context=self.context)) as conn:
                conn.request("GET", "/?lang=zh", headers={"Host": host})
                response = conn.getresponse()
                self.assertEqual(response.status, 200)
                page = response.read().decode()
            self.assertIn(f'href="{cdn}goldbach-icon.svg"', page)
            sprite = cdn if host == "www.goldbach.tech" else ""
            self.assertIn(f'data-brand-sprite="{sprite}agent-icons.svg', page)
        with closing(HTTPSConnection("127.0.0.1", self.port, timeout=15, context=self.context)) as conn:
            conn.request("HEAD", "/stage-results.png")
            response = conn.getresponse()
            self.assertEqual((response.status, response.getheader("Location")), (302, cdn + "stage-results.png"))
        with closing(HTTPSConnection("127.0.0.1", self.port, timeout=15, context=self.context)) as conn:
            conn.request("GET", "/auth/zhihu")
            response = conn.getresponse()
            self.assertIn("script-src 'self';", response.getheader("Content-Security-Policy"))
            self.assertNotIn(cdn.encode(), response.read())

    def get_script_base(self, page, name):
        match = re.search(r'<script src="https://[^"]+/' + re.escape(name) + r'" data-site-script="([^"]+)"', page)
        self.assertIsNotNone(match, name)
        return match[1]
