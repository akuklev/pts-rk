package ptsrk.pointfree.study

import kotlinx.collections.immutable.persistentListOf
import kotlinx.collections.immutable.toPersistentList
import ptsrk.pointfree.typechecker.Axioms
import ptsrk.pointfree.typechecker.Nat
import ptsrk.pointfree.typechecker.NormalTerm
import ptsrk.pointfree.typechecker.Part
import ptsrk.pointfree.typechecker.Part.*
import ptsrk.pointfree.typechecker.Row
import ptsrk.pointfree.typechecker.Rule
import ptsrk.pointfree.typechecker.catalogue
import ptsrk.pointfree.typechecker.eval
import ptsrk.pointfree.typechecker.u

fun catalogueFromSeeds(): Set<Row> {
    fun seed(exposed: Int, result: Part, vararg domains: Part) =
        Rule(persistentListOf(*domains), Nat(exposed), result)

    val pending = ArrayDeque(listOf(
        seed(2, Bx,    Ua, Family, A),
        seed(2, ITerm, Ua, A),
        seed(4, KTerm, Ua, Ub, A, B),
        seed(6, STerm, Ua, Family, Motive, Branch, Section, A)
    ))
    val seen = mutableSetOf<Rule>()
    while (pending.isNotEmpty()) {
        val rule = pending.removeFirst()
        if (!seen.add(rule)) continue
        val cut = rule.lambdas.asInt

        // Expose the next product as a lambda, preserving its annotation and body.
        if (cut < rule.domains.size)
            pending.addLast(rule.copy(lambdas = Nat(cut + 1)))

        // Take the classifier. A bare universe already has its own instruction.
        if (cut > 0) {
            val result = when (rule.tail) {
                ITerm, KTerm -> A
                STerm -> SType
                else -> LastUniverse
            }
            pending.addLast(Rule(rule.domains.subList(0, cut), Nat.ZERO, result))
        }
    }

    val rankedDomains = setOf(Ua, Ub, Family, Motive)
    return seen.mapTo(mutableSetOf()) { rule ->
        // These domains introduce a, b (Ub or Family), and c, once per telescope.
        val ranks = rule.domains.count { it in rankedDomains }
        val fields = if (rule.tail == LastUniverse) ranks + 1 else ranks
        Row(Nat(fields), rule)
    }
}

fun main() {
    val generated = catalogueFromSeeds()
    check(generated.size == catalogue.size && generated == catalogue.toSet())
    val prefixes = generated.filter { it.rule.tail == LastUniverse }
    check(prefixes.size == 46 && prefixes.map { it.rule.domains }.distinct().size == 11)
    println("All 66 descriptors and their rank arities agree, including 46 universe tails on 11 prefixes.")

    val otherOmissions = setOf(Axioms.P.row(Nat(4)), Axioms.K.row(Nat(13)), Axioms.K.row(Nat(14)))
    val kept = Axioms.entries.map { family ->
        (1..family.count.asInt).map { family.row(Nat(it)) }
            .count { it.rule.lambdas != Nat.ZERO && it !in otherOmissions }
    }
    check(kept == listOf(7, 5, 12, 25))
    println("Retained P, I, K, S shapes: $kept (${kept.sum()} in total).")

    val products = generated.filter { it.rule.lambdas == Nat.ZERO }
    check(products.size == 14)
    val samples = listOf(0, 1, 255, 256, 65_280)
    for (row in products) for (offset in samples.indices) {
        val ranks = List(row.fields.asInt) { Nat(samples[(offset + it) % samples.size]) }.toPersistentList()
        val original = row.instantiate(ranks)
        val next = row.copy(rule = row.rule.copy(lambdas = Nat(1)))
        check(next in generated)
        val family = next.instantiate(ranks)
        val familyType = family.type.eval() as NormalTerm.Bind
        val q = (familyType.body as NormalTerm.Sort).rank
        val p = Axioms.P.row(Nat(1)).instantiate(persistentListOf(Nat.ZERO, q))
        val expanded = p(u(ranks.first()))(family)
        check(original.term.eval() == expanded.term.eval() && original.type.eval() == expanded.type.eval())
    }
    println("All ${products.size * samples.size} product expansions agree on subject and type.")
}
