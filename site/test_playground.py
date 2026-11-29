import unittest

from playground.build import renderer_only


class PlaygroundBuildTest(unittest.TestCase):
    def test_keeps_code_and_only_renderer_export(self):
        code = "function helper() {}\nfunction render() {}\n"
        module = code + '''export default {
  "dependency:helper": run_lib(helper, 1),
  "render": run_lib(render, 1),
};
'''
        self.assertEqual(renderer_only(module), code + "export default {render: run_lib(render, 1)};\n")

    def test_rejects_changed_export_format(self):
        for module in ["", 'export default {\n};', 'export default {\n  "render": f,\n  "render": g,\n};']:
            with self.subTest(module=module), self.assertRaises(ValueError):
                renderer_only(module)


if __name__ == "__main__":
    unittest.main()
