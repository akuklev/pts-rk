package ptsrk.explicit.cli

import java.io.OutputStream
import java.nio.ByteOrder
import kotlin.system.exitProcess
import ptsrk.explicit.typechecker.main as typecheck
import ptsrk.explicit.elaborator.main as elaborate

interface Application

@Target(AnnotationTarget.CLASS, AnnotationTarget.CONSTRUCTOR)
annotation class Main

// Give the input bytes an ordered NIO view over the same array.
fun ByteArray.order(order: ByteOrder) = java.nio.ByteBuffer.wrap(this).order(order)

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
    } catch (e: java.nio.BufferUnderflowException) {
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
    when (args.firstOrNull()) {
        "check" -> typecheck()
        "elaborate" -> elaborate(args.drop(1).toTypedArray())
        else -> launch { error("Expected check or elaborate [INPUT|-] [OUTPUT|-]") }
    }
}
