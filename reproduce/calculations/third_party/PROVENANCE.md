# Kerr calculations

The numerical horizon test uses only the geodesic code from Brian Mingus's [LST-v2 repository](https://github.com/mingusb/LST-v2/tree/0af824a5225916caab12aa0e572e2ee86f94a34b/research/src/lrt). The revision is 0af824a5225916caab12aa0e572e2ee86f94a34b. The test program checks the SHA-256 of the geometry module it imports. The geometry file, the Kerr and vendor package initializers, and the upstream PyTorch module are copied from the local implementation. This distribution uses a minimal lrt initializer so the test works without importing the neural network package.

The package includes damiavicensramis's blackhole module, revision f6d2084b7f9ca091a7fc9d46faf6b78c7e86a6d9. Its MIT license and upstream note are beside the source in `lrt/_vendor/bhsim`.
