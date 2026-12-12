package ptsrk.explicit.cli

import java.io.File
import kotlin.system.exitProcess
import ptsrk.explicit.typechecker.check
import ptsrk.explicit.typechecker.Arena.words as checkerMemory
import ptsrk.explicit.elaborator.elaborate
import ptsrk.explicit.elaborator.outputSize
import ptsrk.explicit.elaborator.words as elaboratorMemory

private fun load(memory: IntArray, file: File): Int {
    check(file.length() <= 4L * memory.size)
    val data = file.readBytes()
    for (i in data.indices) {
        val shift = 8 * (i % 4)
        val old = if (shift == 0) 0 else memory[i / 4]
        memory[i / 4] = old or ((data[i].toInt() and 255) shl shift)
    }
    return data.size
}

private fun run(args: List<String>) {
    when {
        args.size == 2 && args[0] == "check" ->
            check(check(load(checkerMemory, File(args[1]))) == 1)
        args.size == 3 && args[0] == "elaborate" -> {
            val first = elaborate(load(elaboratorMemory, File(args[1]))) / 4
            val result = ByteArray(outputSize()) { i ->
                (elaboratorMemory[first + i / 4] ushr (8 * (i % 4))).toByte()
            }
            File(args[2]).writeBytes(result)
        }
        else -> error("Expected check INPUT or elaborate INPUT OUTPUT")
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
    } catch (e: IllegalStateException) {
        System.err.println(e.message)
        exitProcess(2)
    }
}
