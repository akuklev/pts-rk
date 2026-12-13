import java.io.ByteArrayInputStream;
import java.io.IOException;
import java.io.InputStream;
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
            // Simulate a pipe delivering one byte at a time, with the writer
            // still open after the LF of a malformed title. Rejection needs no next byte.
            var bad = new InputStream() {
                int count;
                @Override public int read(byte[] b, int off, int len) {
                    if (len == 0) return 0;
                    b[off] = (byte) read();
                    return 1;
                }
                @Override public int read() {
                    if (count == 4) throw new AssertionError("Waited for data after bad header");
                    return ++count == 4 ? '\n' : 'x';
                }
            };
            System.setIn(bad);
            try {
                new Typechecker();
                throw new AssertionError("Accepted bad header");
            } catch (IllegalArgumentException expected) {
                if (bad.count != 4) throw new AssertionError("Incomplete header read");
            }
            // Report a broken pipe even if it breaks just after the last proof.
            var failure = new IOException("broken pipe");
            System.setIn(new InputStream() {
                final ByteArrayInputStream source = new ByteArrayInputStream(certificate);
                @Override public int read(byte[] b, int off, int len) throws IOException {
                    int n = source.read(b, off, len);
                    if (n < 0) throw failure;
                    return n;
                }
                @Override public int read() throws IOException {
                    int b = source.read();
                    if (b < 0) throw failure;
                    return b;
                }
            });
            try {
                new Typechecker();
                throw new AssertionError("Accepted failed input as EOF");
            } catch (Exception ex) {
                if (ex != failure) throw ex;
            }
        } finally {
            System.setIn(stdin);
        }
    }
}
