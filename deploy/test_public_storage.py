import os
from email.message import Message
from io import BytesIO
import sys
import unittest
from types import SimpleNamespace
from unittest.mock import Mock, patch

from deploy import public_storage as storage


SITE_KEY = "assets/site/" + "a" * 64 + "/site.css"
LOGO_KEY = "uploads/sponsors/17-8.png"
ENV = {
    "GOLDBACH_CDN_BASE_URL": "https://cdn.example.com",
    "GOLDBACH_OSS_BUCKET": "project-bucket",
    "GOLDBACH_OSS_ENDPOINT": "https://oss-cn-hangzhou-internal.aliyuncs.com",
    "OSS_ACCESS_KEY_ID": "test-id",
    "OSS_ACCESS_KEY_SECRET": "test-secret",
}


class PublicStorageTests(unittest.TestCase):
    def setUp(self):
        override = patch.dict(os.environ, ENV, clear=True)
        override.start()
        self.addCleanup(override.stop)

    def test_cdn_mapping_is_local_and_consistent(self):
        with patch.dict(os.environ, {"GOLDBACH_CDN_BASE_URL": "https://cdn.example.com/static/"}, clear=True):
            with patch.dict(sys.modules, {"alibabacloud_oss_v2": None}):
                self.assertEqual(storage.cdn_url(SITE_KEY), "https://cdn.example.com/static/" + SITE_KEY)
        for key in ("uploads/private/key", "assets/site/../private", "uploads/sponsors/%2e%2e/x",
                    "assets/site/a//b", "/uploads/sponsors/a", "uploads/sponsors/a?preview"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                storage.delete_object(key)
        for base in ("http://cdn.example.com", "https://user:password@cdn.example.com",
                     "https://cdn.example.com/?key", "https://cdn.example.com/#ref",
                     "https://cdn.example.com/../private", "https://[incomplete"):
            with self.subTest(base=base), patch.dict(os.environ, GOLDBACH_CDN_BASE_URL=base):
                with self.assertRaises(storage.StorageConfigError):
                    storage.cdn_url(LOGO_KEY)

    def test_storage_target_identifies_bucket_region_and_canonical_base(self):
        with patch.dict(os.environ, GOLDBACH_CDN_BASE_URL="https://CDN.example.com/Site/"):
            private_target = storage.storage_target()
            self.assertEqual(private_target, ("project-bucket", "cn-hangzhou", "https://cdn.example.com/Site"))
            with patch.dict(os.environ, GOLDBACH_OSS_ENDPOINT="oss-cn-hangzhou.aliyuncs.com"):
                self.assertEqual(storage.storage_target(), private_target)

    def test_region_and_required_configuration(self):
        self.assertEqual(storage._endpoint(), (ENV["GOLDBACH_OSS_ENDPOINT"], "cn-hangzhou"))
        with patch.dict(os.environ, GOLDBACH_OSS_ENDPOINT="oss-us-west-1.aliyuncs.com"):
            self.assertEqual(storage._endpoint(), ("https://oss-us-west-1.aliyuncs.com", "us-west-1"))
        for value in ("http://oss-cn-test.aliyuncs.com", "https://unrelated.example.com",
                      "https://example:secret@oss-cn-test.aliyuncs.com", "oss-cn-test.aliyuncs.com/path"):
            with self.subTest(endpoint=value), patch.dict(os.environ, GOLDBACH_OSS_ENDPOINT=value):
                with self.assertRaises(storage.StorageConfigError):
                    storage.put_object(SITE_KEY, b"x", "text/css", "no-cache")
        with patch.dict(os.environ, {}, clear=True):
            with self.assertRaisesRegex(storage.StorageConfigError, "GOLDBACH_OSS_BUCKET"):
                storage.delete_object(LOGO_KEY)
            with self.assertRaisesRegex(storage.StorageConfigError, "GOLDBACH_CDN_BASE_URL"):
                storage.cdn_url(LOGO_KEY)

    def test_credentials_require_one_complete_source(self):
        with patch.object(storage, "_credential_client") as provider:
            with patch.dict(os.environ, OSS_SESSION_TOKEN="test-temporary"):
                storage._credentials()
                provider.assert_called_with(None, "test-id", "test-secret", "test-temporary")
            with patch.dict(os.environ, {"GOLDBACH_OSS_ECS_ROLE": "website-role"}, clear=True):
                storage._credentials()
                provider.assert_called_with("website-role", None, None, None)
            for settings in ({}, {"OSS_SESSION_TOKEN": "token"}, {"OSS_ACCESS_KEY_ID": "partial"},
                             {"GOLDBACH_OSS_ECS_ROLE": "role", "OSS_ACCESS_KEY_SECRET": "ambiguous"}):
                with self.subTest(settings=list(settings)), patch.dict(os.environ, settings, clear=True):
                    with self.assertRaises(storage.StorageConfigError):
                        storage._credentials()

    def test_oss_requests_preserve_body_type_cache_and_inherit_bucket_acl(self):
        sdk = SimpleNamespace(PutObjectRequest=SimpleNamespace, DeleteObjectRequest=SimpleNamespace)
        cache = "public, max-age=31536000, immutable"
        with patch.dict(sys.modules, {"alibabacloud_oss_v2": sdk}), \
                patch.object(storage, "_oss_client") as client, patch.object(storage, "_credentials"):
            storage.put_object(SITE_KEY, b"body", "text/css", cache)
            request = client.return_value.put_object.call_args.args[0]
            self.assertEqual(vars(request), {"key": SITE_KEY, "body": b"body", "bucket": "project-bucket",
                                             "content_type": "text/css", "cache_control": cache, "forbid_overwrite": True})
            storage.put_object(LOGO_KEY, b"png", "image/png", "no-cache")
            self.assertFalse(client.return_value.put_object.call_args.args[0].forbid_overwrite)
            storage.delete_object(LOGO_KEY)
            request = client.return_value.delete_object.call_args.args[0]
            self.assertEqual(vars(request), {"key": LOGO_KEY, "bucket": "project-bucket"})
            client.return_value.delete_object.side_effect = RuntimeError("signed header: sensitive-value")
            with self.assertRaisesRegex(RuntimeError, "DeleteObject failed") as raised:
                storage.delete_object(LOGO_KEY)
            self.assertNotIn("sensitive-value", str(raised.exception))

    def test_immutable_conflict_only_accepts_the_existing_file_error(self):
        class ServiceError(Exception):
            status_code = 409
            code = "FileAlreadyExists"

        class OperationError(Exception):
            def unwrap(self):
                return self.args[0]

        sdk = SimpleNamespace(PutObjectRequest=SimpleNamespace,
                              exceptions=SimpleNamespace(ServiceError=ServiceError, OperationError=OperationError))
        with patch.dict(sys.modules, {"alibabacloud_oss_v2": sdk}), patch.object(storage, "_credentials"), \
                patch.object(storage, "_oss_client") as client:
            error = ServiceError()
            client.return_value.put_object.side_effect = OperationError(error)
            storage.put_object(SITE_KEY, b"data", "text/css", "immutable")
            with self.assertRaisesRegex(RuntimeError, "PutObject"):
                storage.put_object(LOGO_KEY, b"data", "image/png", "no-cache")
            error.code = "OperationAborted"
            with self.assertRaisesRegex(RuntimeError, "PutObject"):
                storage.put_object(SITE_KEY, b"data", "text/css", "immutable")

    def test_cdn_verification_checks_public_bytes_status_url_and_mime(self):
        url = storage.cdn_url(SITE_KEY)
        for status, target, mime, data, valid in (
            (200, url, "text/css; charset=utf-8", b"body", True), (206, url, "text/css", b"body", False),
            (200, url + "/other", "text/css", b"body", False), (200, url, "text/html", b"body", False),
            (200, url, "text/css", b"body-extra", False),
        ):
            response = BytesIO(data)
            response.status, response.geturl, response.headers = status, lambda: target, Message()
            response.headers["Content-Type"] = mime
            with self.subTest(target=target, mime=mime, data=data), patch.object(storage, "urlopen", return_value=response) as read:
                if valid:
                    storage.verify_object(SITE_KEY, b"body", "text/css")
                else:
                    with self.assertRaises(ValueError):
                        storage.verify_object(SITE_KEY, b"body", "text/css")
                self.assertEqual(read.call_args.args[0].get_header("Accept-encoding"), "identity")

    def test_refresh_submits_only_the_exact_file_and_requires_acceptance(self):
        for wrong in (SITE_KEY, "uploads/sponsors/", "uploads/sponsors/1.png"):
            with self.subTest(key=wrong), self.assertRaises(ValueError):
                storage.delete_object(wrong)
            with self.assertRaises(ValueError):
                storage.refresh_object(wrong)
        cdn = Mock()
        cdn.refresh_object_caches.return_value = SimpleNamespace(body=SimpleNamespace(refresh_task_id="task-123"))
        modules = {
            "alibabacloud_cdn20180510.client": SimpleNamespace(Client=lambda config: cdn),
            "alibabacloud_cdn20180510.models": SimpleNamespace(RefreshObjectCachesRequest=SimpleNamespace),
            "alibabacloud_tea_openapi.utils_models": SimpleNamespace(Config=SimpleNamespace),
        }
        with patch.dict(sys.modules, modules), patch.object(storage, "_credentials"):
            self.assertEqual(storage.refresh_object(LOGO_KEY), "task-123")
            self.assertEqual(vars(cdn.refresh_object_caches.call_args.args[0]), {
                "object_path": "https://cdn.example.com/" + LOGO_KEY, "object_type": "File",
            })
            cdn.refresh_object_caches.return_value.body.refresh_task_id = None
            with self.assertRaisesRegex(RuntimeError, "no refresh task ID"):
                storage.refresh_object(LOGO_KEY)


if __name__ == "__main__":
    unittest.main()
