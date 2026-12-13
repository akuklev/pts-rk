import java.io.ByteArrayInputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import ptsrk.explicit.typechecker.Typechecker;

class Applications {
    public static void main(String[] args) throws Exception {
        byte[] certificate = Files.readAllBytes(Path.of(args[0]));
        var stdin = System.in;
        try {
            var stream = new ByteArrayInputStream(certificate) {
                @Override public byte[] readAllBytes() { throw new AssertionError("Buffered the whole certificate"); }
            };
            System.setIn(stream);
            var checker = new Typechecker();
            if (stream.read() != -1 || checker.getVerifier().getStatementCount() != 1 || checker.getVerifier().getDepth() != 0)
                throw new AssertionError("Incomplete judgment");
            byte[] corrupt = certificate.clone();
            corrupt[0] = 0;
            var bad = new ByteArrayInputStream(corrupt);
            System.setIn(bad);
            try {
                new Typechecker();
                throw new AssertionError("Accepted bad header");
            } catch (IllegalArgumentException expected) {
                if (bad.available() != corrupt.length - 4) throw new AssertionError("Read past bad header");
            }
        } finally {
            System.setIn(stdin);
        }
    }
}
