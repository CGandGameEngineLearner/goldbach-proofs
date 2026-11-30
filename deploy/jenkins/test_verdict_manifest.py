import hashlib
import unittest

from verdict_manifest import build_manifest


class VerdictManifestTests(unittest.TestCase):
    def test_bilingual_cut_descriptions_with_lf_and_crlf(self):
        module = "Conjectures.Cuts.Example"
        output = "\n".join((
            f"MODULES {module}", f"DEFS {module}",
            "CHILDREN 2", "CHILD 1 A", "CHILD 2 B", f"ACCEPTED (reduce): {module};",
        ))
        comments = (
            "-- child 1 zh: 第一项", "-- child 1 en: First premise",
            "-- child 2 zh: 第二项", "-- child 2 en: Second premise",
        )
        for newline in ("\n", "\r\n"):
            with self.subTest(newline=newline):
                proof = (newline.join(comments) + newline).encode()
                manifest = build_manifest(output, module, proof, self.fail, kind="reduce")
                self.assertEqual(manifest.get("child_descriptions"), [
                    {"zh": "第一项", "en": "First premise"},
                    {"zh": "第二项", "en": "Second premise"},
                ])
                self.assertEqual(manifest["rests_on"][0]["sha256"], hashlib.sha256(proof).hexdigest())
