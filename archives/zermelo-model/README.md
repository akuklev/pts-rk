# Zermelo model archive

The retired reference and material Bounded Zermelo developments are preserved together on the local Git branch `archive/zermelo-model`, commit `5dd90b45fb936b675777908e980edce0962dd3f2`. The [standalone Git bundle](zermelo-model.bundle) restores that branch offline.

The archive contains both source trees, the model exposition, the vendored ZFC library and its license, and 88 model-specific verification directories. It includes the 59 files of `theories/BZC_model` recovered from Git history. The supplied-hierarchy soundness theorem and the unfinished material reduction are documented separately in their original READMEs. The historical reference-model paths in the research checkout continue to support replay of earlier builds.

From the project root:

```sh
git clone --branch archive/zermelo-model archives/zermelo-model/zermelo-model.bundle zermelo-restored
(cd zermelo-restored && shasum -a 256 -c SHA256SUMS)
```

The bundle SHA-256 is `2f381a727a75619f0aa34b3b935a972543c1e4160684c8f475344114dd10119e`. A fresh clone passed Git object verification and all 1,722 payload checks.
