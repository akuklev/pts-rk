package ptsrk.explicit.cli

import it.unimi.dsi.fastutil.ints.IntArrayList

// The listings import this specialization as ArrayList. Only Int is admissible.
@Suppress("FINAL_UPPER_BOUND")
class Int32List<T : Int>(capacity: Int) {
    private val data = IntArrayList(capacity)

    val size: Int get() = data.size
    fun add(value: Int) { data.add(value) }
    fun clear() = data.clear()
    operator fun get(index: Int): Int = data.getInt(index)
    operator fun set(index: Int, value: Int) { data.set(index, value) }
}
