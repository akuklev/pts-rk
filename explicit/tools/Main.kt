package ptsrk.explicit.cli

import kotlin.system.exitProcess
import ptsrk.explicit.typechecker.Checker
import ptsrk.explicit.elaborator.main as elaborate

interface Application

@Target(AnnotationTarget.CLASS, AnnotationTarget.CONSTRUCTOR)
annotation class Main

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
    } catch (e: java.io.EOFException) {
        System.err.println("Incomplete certificate")
        exitProcess(1)
    } catch (e: java.nio.charset.CharacterCodingException) {
        System.err.println("Invalid certificate title")
        exitProcess(1)
    } catch (e: java.io.IOException) {
        System.err.println(e.message)
        exitProcess(2)
    } catch (e: RuntimeException) {
        // readln() reports EOF before the first character as a RuntimeException.
        System.err.println(e.message ?: e.toString())
        exitProcess(1)
    }
}

fun main(args: Array<String>) {
    when (args.firstOrNull()) {
        "check" -> Checker.main(args.drop(1).toTypedArray())
        "elaborate" -> elaborate(args.drop(1).toTypedArray())
        else -> launch { error("Expected check or elaborate [INPUT|-] [OUTPUT|-]") }
    }
}
