import java.io.ByteArrayInputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import ptsrk.explicit.typechecker.Typechecker;
import static ptsrk.explicit.typechecker.CheckerKt.check;

class Applications {
    public static void main(String[] args) throws Exception {
        byte[] certificate = Files.readAllBytes(Path.of(args[0]));
        var first = new Typechecker();
        var second = new Typechecker();
        int length = first.read(new ByteArrayInputStream(certificate));

        certificate[0] = 0; // Load a bad XPR1 header in the other application.
        second.read(new ByteArrayInputStream(certificate));
        if (check(first, length) != 1) throw new AssertionError("Lost first certificate");
        int end = first.getCursor();
        try {
            check(second, length);
            throw new AssertionError("Accepted a bad header");
        } catch (IllegalArgumentException expected) {
            if (first.getCursor() != end) throw new AssertionError("Shared parser cursor");
        }
    }
}
