package ptsrk.explicit.cli

import it.unimi.dsi.fastutil.longs.LongArrayList

// The listings import this specialization as ArrayList. Only Long is admissible.
@Suppress("FINAL_UPPER_BOUND")
class Int64List<T : Long>(capacity: Int) {
    private val data = LongArrayList(capacity)

    val size: Long get() = data.size.toLong()
    fun add(value: Long) { data.add(value) }
    fun clear() = data.clear()
    operator fun get(index: Long): Long = data.getLong(index.toInt())
    operator fun set(index: Long, value: Long) { data.set(index.toInt(), value) }
}
