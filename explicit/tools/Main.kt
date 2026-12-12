package ptsrk.explicit.cli

import java.io.InputStream
import java.io.OutputStream
import java.util.function.IntConsumer
import kotlin.system.exitProcess
import ptsrk.explicit.typechecker.main as typecheck
import ptsrk.explicit.elaborator.main as elaborate

interface Application

@Target(AnnotationTarget.CONSTRUCTOR)
annotation class Main

fun readWords(input: InputStream, words: Int32List<Int>, ensure: IntConsumer): Int {
    val chunk = ByteArray(DEFAULT_BUFFER_SIZE)
    var length = 0
    while (true) {
        val count = input.read(chunk)
        if (count < 0) return length
        val end = length.toLong() + count
        ensure.accept(((end + 3) ushr 2).toInt())
        for (i in 0 until count) {
            val at = length + i
            val shift = (at % 4) shl 3
            val old = if (shift == 0) 0 else words[at / 4]
            words[at / 4] = old or ((chunk[i].toInt() and 255) shl shift)
        }
        length = end.toInt()
    }
}

fun writeWords(output: OutputStream, words: Int32List<Int>, start: Int, size: Int) {
    val chunk = ByteArray(DEFAULT_BUFFER_SIZE)
    var offset = 0
    while (offset < size) {
        val count = minOf(size - offset, chunk.size)
        for (i in 0 until count) {
            val at = start + offset + i
            chunk[i] = (words[at / 4] ushr ((at % 4) shl 3)).toByte()
        }
        output.write(chunk, 0, count)
        offset += count
    }
    output.flush()
}

fun launch(start: () -> Unit) {
    try {
        start()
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

fun main(args: Array<String>) {
    val paths = args.drop(1).toTypedArray()
    when (args.firstOrNull()) {
        "check" -> typecheck(paths)
        "elaborate" -> elaborate(paths)
        else -> launch { error("Expected check [INPUT|-] or elaborate [INPUT|-] [OUTPUT|-]") }
    }
}
