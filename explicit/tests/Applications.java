import java.io.ByteArrayInputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import ptsrk.explicit.typechecker.Typechecker;
import static ptsrk.explicit.typechecker.CheckerKt.check;

class Applications {
    public static void main(String[] args) throws Exception {
        byte[] certificate = Files.readAllBytes(Path.of(args[0]));
        var stdin = System.in;
        Typechecker first, second;
        try {
            System.setIn(new ByteArrayInputStream(certificate));
            first = new Typechecker();
            // Split XPR2 words across reads and exercise the no-argument entry.
            System.setIn(new ByteArrayInputStream(certificate) {
                @Override public int read(byte[] b, int off, int len) {
                    return super.read(b, off, Math.min(3, len));
                }
            });
            second = new Typechecker();
        } finally {
            System.setIn(stdin);
        }

        int size = first.getStatements().size();
        second.getInput().put(0, 0); // Corrupt the other application's XPR2 header.
        if (check(first) != 1) throw new AssertionError("Lost first certificate");
        if (first.getStatements().size() != size || !first.getContext().isEmpty())
            throw new AssertionError("Replay retained a stale statement or binder");
        int end = first.getInput().position();
        try {
            check(second);
            throw new AssertionError("Accepted a bad header");
        } catch (IllegalArgumentException expected) {
            if (first.getInput().position() != end) throw new AssertionError("Shared parser cursor");
        }
    }
}
