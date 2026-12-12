package ptsrk.explicit.cli

import java.io.File
import java.io.InputStream
import java.io.OutputStream
import kotlin.system.exitProcess
import ptsrk.explicit.typechecker.Arena as CheckerArena
import ptsrk.explicit.typechecker.check
import ptsrk.explicit.elaborator.Arena as ElaboratorArena
import ptsrk.explicit.elaborator.elaborate
import ptsrk.explicit.elaborator.outputSize

private fun load(input: InputStream, ensure: (Int) -> Unit, memory: () -> IntArray): Int {
    val chunk = ByteArray(DEFAULT_BUFFER_SIZE)
    var length = 0
    while (true) {
        val count = input.read(chunk)
        if (count < 0) return length
        val end = length.toLong() + count
        ensure(((end + 3) ushr 2).toInt())
        val words = memory()
        for (i in 0 until count) {
            val at = length + i
            val shift = 8 * (at % 4)
            val old = if (shift == 0) 0 else words[at / 4]
            words[at / 4] = old or ((chunk[i].toInt() and 255) shl shift)
        }
        length = end.toInt()
    }
}

private fun writeResult(output: OutputStream, start: Int, size: Int) {
    val chunk = ByteArray(DEFAULT_BUFFER_SIZE)
    val words = ElaboratorArena.words
    var offset = 0
    while (offset < size) {
        val count = minOf(size - offset, chunk.size)
        for (i in 0 until count) {
            val at = start + offset + i
            chunk[i] = (words[at / 4] ushr (8 * (at % 4))).toByte()
        }
        output.write(chunk, 0, count)
        offset += count
    }
    output.flush()
}

private fun run(args: List<String>) {
    val checking = args.firstOrNull() == "check"
    check(checking && args.size <= 2 || args.firstOrNull() == "elaborate" && args.size <= 3) {
        "Expected check [INPUT|-] or elaborate [INPUT|-] [OUTPUT|-]"
    }
    val path = args.getOrNull(1) ?: "-"
    val length = (if (path == "-") System.`in` else File(path).inputStream()).use {
        if (checking) load(it, CheckerArena::ensure) { CheckerArena.words }
        else load(it, ElaboratorArena::ensure) { ElaboratorArena.words }
    }
    if (checking) {
        check(check(length) == 1)
    } else {
        val start = elaborate(length)
        val output = args.getOrNull(2) ?: "-"
        if (output == "-") {
            writeResult(System.out, start, outputSize())
            check(!System.out.checkError()) { "Could not write certificate to stdout" }
        } else File(output).outputStream().use { writeResult(it, start, outputSize()) }
    }
}

fun main(args: Array<String>) {
    try {
        run(args.toList())
    } catch (e: IllegalArgumentException) {
        System.err.println("Certificate rejected")
        exitProcess(1)
    } catch (e: StackOverflowError) {
        System.err.println("Call stack exhausted")
        exitProcess(2)
    } catch (e: OutOfMemoryError) {
        System.err.println("Arena allocation failed")
        exitProcess(2)
    } catch (e: IllegalStateException) {
        System.err.println(e.message)
        exitProcess(2)
    } catch (e: java.io.IOException) {
        System.err.println(e.message)
        exitProcess(2)
    }
}
