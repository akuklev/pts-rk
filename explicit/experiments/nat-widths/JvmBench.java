import java.io.ByteArrayInputStream;
import java.nio.file.Files;
import java.nio.file.Path;

public class JvmBench {
    static final Runnable[] check = {baseline.Checker::checkStdIn, compact.Checker::checkStdIn};
    static final ByteArrayInputStream[] streams = new ByteArrayInputStream[2];

    static void reject(int which, byte[] bad) {
        System.setIn(new ByteArrayInputStream(bad));
        try { check[which].run(); }
        catch (Exception expected) { return; }
        throw new AssertionError("Invalid certificate accepted");
    }

    static double batch(int which, int count) {
        var stream = streams[which];
        System.setIn(stream);
        long start = System.nanoTime();
        for (int i = 0; i < count; ++i) {
            stream.reset();
            check[which].run();
        }
        return (System.nanoTime() - start) / (count * 1000.0);
    }

    public static void main(String[] args) throws Exception {
        Path work = Path.of(args[0]);
        int round = Integer.parseInt(args[1]);
        for (int j = 0; j < 2; ++j) {
            String name = j == 0 ? "baseline" : "compact";
            for (String file : new String[]{name + "-edges.xpr", name + ".xpr"}) {
                byte[] sample = Files.readAllBytes(work.resolve(file));
                System.setIn(new ByteArrayInputStream(sample));
                check[j].run();
                byte[] bad = sample.clone();
                bad[bad.length - 1] = 126;
                reject(j, bad);
                reject(j, java.util.Arrays.copyOf(sample, sample.length - 1));
                streams[j] = new ByteArrayInputStream(sample);
            }
        }
        for (int i = 0; i < 10; ++i) { batch(i % 2, 180); batch(1 - i % 2, 180); }
        for (int block = 0; block < 12; ++block) {
            int a = (round + block) % 2;
            double[] times = new double[2];
            for (int which : new int[]{a, 1-a, 1-a, a}) times[which] += batch(which, 180) / 2;
            System.out.printf(java.util.Locale.ROOT, "jvm,%d,%d,%.6f,%.6f%n", round, block, times[0], times[1]);
        }
    }
}
