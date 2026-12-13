(module
  (import "stdin" "read" (func $refill (param i32 i32) (result i32)))
  ;; Internal word offsets count eight-byte slots. The host supplies byte lengths as i32.
  (func $address (param $word i64) (result i32)
    (i32.wrap_i64 (i64.shl (local.get $word) (i64.const 3))))
  (memory (export "memory") 1 32767)
  (global $maxPages i64 (i64.const 0x7fff))
  (func $maxWords (result i64)
    (i64.shl (global.get $maxPages) (i64.const 13)))
  (global $resource (export "resource") (mut i32) (i32.const 0))
  (global $free (mut i64) (i64.const 0))
  (func $arenaWords (result i64)
    (i64.shl (i64.extend_i32_u (memory.size)) (i64.const 13)))
  (func $exhausted
    (global.set $resource (i32.const 1)) unreachable)
  (func $ensure (param $needed i64) (local $pages i64) (local $twice i64)
    (if (i64.gt_u (local.get $needed) (call $maxWords)) (then (call $exhausted)))
    (if (i64.le_u (local.get $needed) (call $arenaWords)) (then return))
    (local.set $pages (i64.shr_u (i64.add (local.get $needed) (i64.const 8191)) (i64.const 13)))
    (local.set $twice (i64.shl (i64.extend_i32_u (memory.size)) (i64.const 1)))
    (if (i64.gt_u (local.get $twice) (local.get $pages)) (then (local.set $pages (local.get $twice))))
    (if
      (i64.gt_u (local.get $pages) (global.get $maxPages))
      (then (local.set $pages (global.get $maxPages))))
    (if
      (i32.eq
        (memory.grow (i32.wrap_i64 (i64.sub (local.get $pages) (i64.extend_i32_u (memory.size)))))
        (i32.const -1))
      (then (call $exhausted))))
  (func (export "ensure") (param $n i32) (call $ensure (i64.extend_i32_s (local.get $n))))
  (func $reserve (param $count i64) (result i64) (local $p i64) (local $end i64)
    (local.set $p (global.get $free))
    (if
      (i64.gt_u (local.get $count) (i64.sub (call $maxWords) (local.get $p)))
      (then (call $exhausted)))
    (local.set $end (i64.add (local.get $p) (local.get $count)))
    (if (i64.gt_u (local.get $end) (call $arenaWords)) (then (call $ensure (local.get $end))))
    (global.set $free (local.get $end))
    (local.get $p))
  (func $isBinary (param $tag i64) (result i64)
    (if (result i64)
      (i64.ge_s (local.get $tag) (i64.const 2))
      (then (i64.extend_i32_u (i64.le_s (local.get $tag) (i64.const 4))))
      (else (i64.const 0))))
  (func $first (param $p i64) (result i64)
    (i64.load offset=8 (call $address (local.get $p))))
  (func $second (param $p i64) (result i64)
    (i64.load offset=16 (call $address (local.get $p))))
  (func $volume (param $p i64) (result i64)
    (i64.load offset=24 (call $address (local.get $p))))
  (func $tree (param $tag i64) (param $a i64) (param $b i64) (result i64) (local $p i64)
    (local $size i64)
    (local.set $p (call $reserve (i64.const 4)))
    (local.set $size (i64.const 1))
    (if
      (i32.wrap_i64 (call $isBinary (local.get $tag)))
      (then
        (local.set $size
          (i64.add
            (local.get $size)
            (i64.add (call $volume (local.get $a)) (call $volume (local.get $b)))))))
    (i64.store (call $address (local.get $p)) (local.get $tag))
    (i64.store offset=8 (call $address (local.get $p)) (local.get $a))
    (i64.store offset=16 (call $address (local.get $p)) (local.get $b))
    (i64.store offset=24 (call $address (local.get $p)) (local.get $size))
    (return (local.get $p)) unreachable)
  (global $cursor (mut i64) (i64.const 0))
  (global $limit (mut i64) (i64.const 0))
  (global $statements (mut i64) (i64.const 0))
  (global $context (mut i64) (i64.const 0))
  (global $erased (mut i64) (i64.const 0))
  (func $statementSlot (param $index i64) (result i64)
    (i64.shl (i64.add (global.get $statements) (local.get $index)) (i64.const 3)))
  ;; In streaming mode [base,limit) occupies the first page. Keep a split field across refills.
  (global $stream (mut i32) (i32.const 0))
  (global $base (mut i64) (i64.const 0))
  (func $available (param $width i64) (result i32) (local $left i32) (local $got i32)
    (if (i64.le_u (i64.add (global.get $cursor) (local.get $width)) (global.get $limit))
      (then (return (i32.const 1))))
    (if (i32.eqz (global.get $stream)) (then (return (i32.const 0))))
    (local.set $left (i32.wrap_i64 (i64.sub (global.get $limit) (global.get $cursor))))
    (memory.copy (i32.const 0) (i32.wrap_i64 (i64.sub (global.get $cursor) (global.get $base))) (local.get $left))
    (global.set $base (global.get $cursor))
    (loop $more
      (local.set $got (call $refill (local.get $left) (i32.sub (i32.const 65536) (local.get $left))))
      (if (i32.gt_u (local.get $got) (i32.sub (i32.const 65536) (local.get $left))) (then unreachable))
      (if (i32.eqz (local.get $got)) (then (return (i32.const 0))))
      (local.set $left (i32.add (local.get $left) (local.get $got)))
      (global.set $limit (i64.add (global.get $base) (i64.extend_i32_u (local.get $left))))
      (br_if $more (i64.lt_u (i64.extend_i32_u (local.get $left)) (local.get $width))))
    (i32.const 1))
  (func $take (param $width i64) (result i32) (local $p i32)
    (if (i32.eqz (call $available (local.get $width))) (then unreachable))
    (local.set $p (i32.wrap_i64 (i64.sub (global.get $cursor) (global.get $base))))
    (global.set $cursor (i64.add (global.get $cursor) (local.get $width)))
    (local.get $p))
  (func $u32 (result i64) (i64.load32_u align=1 (call $take (i64.const 4))))
  (func $payload (param $tag i64) (result i64)
    (if (result i64) (i64.eqz (local.get $tag))
      (then (i64.load align=1 (call $take (i64.const 8))))
      (else (call $u32))))
  (func $productRank (param $a i64) (param $b i64) (result i64)
    (if (i64.lt_s (local.get $a) (local.get $b)) (then (return (local.get $b))))
    (if (i64.eq (local.get $a) (i64.const 0x7fff_ffff_ffff_ffff)) (then unreachable))
    (i64.add (local.get $a) (i64.const 1)))
  (func $literal (param $entry i64) (param $depth i64) (result i64) (local $tag i64) (local $end i64)
    (local $a i64) (local $b i64)
    (local.set $tag (i64.load8_u (call $take (i64.const 1))))
    (local.set $end (call $u32))
    (if (i64.le_u (local.get $end) (global.get $cursor)) (then unreachable))
    (local.set $a (i64.const 0))
    (local.set $b (i64.const 0))
    (if
      (i32.wrap_i64 (call $isBinary (local.get $tag)))
      (then
        (local.set $a (call $literal (local.get $entry) (local.get $depth)))
        (local.set $b
          (call $literal
            (local.get $entry)
            (i64.add (local.get $depth) (i64.extend_i32_u (i64.ne (local.get $tag) (i64.const 2)))))))
      (else
        (local.set $a (call $payload (local.get $tag)))
        (if (i64.lt_s (local.get $a) (i64.const 0)) (then unreachable))
        (if
          (i64.eqz
            (i64.or
              (i64.extend_i32_u (i64.eq (local.get $tag) (i64.const 0)))
              (i64.or
                (i64.and
                  (i64.extend_i32_u (i64.eq (local.get $tag) (i64.const 1)))
                  (i64.extend_i32_u (i64.lt_s (local.get $a) (local.get $depth))))
                (i64.and
                  (i64.extend_i32_u (i64.eq (local.get $tag) (i64.const 6)))
                  (i64.extend_i32_u (i64.lt_s (local.get $a) (local.get $entry)))))))
          (then unreachable))))
    (if (i64.ne (global.get $cursor) (local.get $end)) (then unreachable))
    (return (call $tree (local.get $tag) (local.get $a) (local.get $b))) unreachable)
  (func $lifted (param $a i64) (param $b i64) (param $by i64) (param $cut i64) (result i64)
    (local $tag i64)
    (if
      (if (result i32)
        (i64.ne (call $volume (local.get $a)) (call $volume (local.get $b)))
        (then (i32.const 1))
        (else
          (i64.ne (i64.load (call $address (local.get $a))) (i64.load (call $address (local.get $b))))))
      (then (return (i64.const 0))))
    (local.set $tag (i64.load (call $address (local.get $a))))
    (if
      (i32.wrap_i64 (call $isBinary (local.get $tag)))
      (then
        (return
          (if (result i64)
            (i32.wrap_i64
              (call $lifted
                (call $first (local.get $a))
                (call $first (local.get $b))
                (local.get $by)
                (local.get $cut)))
            (then
              (call $lifted
                (call $second (local.get $a))
                (call $second (local.get $b))
                (local.get $by)
                (i64.add (local.get $cut) (i64.extend_i32_u (i64.ne (local.get $tag) (i64.const 2))))))
            (else (i64.const 0))))))
    (if
      (if (result i32)
        (i64.eq (local.get $tag) (i64.const 1))
        (then (i64.ge_s (call $first (local.get $a)) (local.get $cut)))
        (else (i32.const 0)))
      (then
        (return
          (i64.extend_i32_u
            (i64.eq
              (i64.add (call $first (local.get $a)) (local.get $by))
              (call $first (local.get $b)))))))
    (return (i64.extend_i32_u (i64.eq (call $first (local.get $a)) (call $first (local.get $b)))))
    unreachable)
  (func $replaced (param $body i64) (param $arg i64) (param $target i64) (param $cut i64)
    (result i64) (local $tag i64)
    (if
      (i64.gt_s (call $volume (local.get $body)) (call $volume (local.get $target)))
      (then (return (i64.const 0))))
    (local.set $tag (i64.load (call $address (local.get $body))))
    (if
      (if (result i32)
        (i64.eq (local.get $tag) (i64.const 1))
        (then (i64.eq (call $first (local.get $body)) (local.get $cut)))
        (else (i32.const 0)))
      (then
        (return (call $lifted (local.get $arg) (local.get $target) (local.get $cut) (i64.const 0)))))
    (if
      (i64.ne (local.get $tag) (i64.load (call $address (local.get $target))))
      (then (return (i64.const 0))))
    (if
      (i32.wrap_i64 (call $isBinary (local.get $tag)))
      (then
        (return
          (if (result i64)
            (i32.wrap_i64
              (call $replaced
                (call $first (local.get $body))
                (local.get $arg)
                (call $first (local.get $target))
                (local.get $cut)))
            (then
              (call $replaced
                (call $second (local.get $body))
                (local.get $arg)
                (call $second (local.get $target))
                (i64.add (local.get $cut) (i64.extend_i32_u (i64.ne (local.get $tag) (i64.const 2))))))
            (else (i64.const 0))))))
    (if
      (if (result i32)
        (i64.eq (local.get $tag) (i64.const 1))
        (then (i64.gt_s (call $first (local.get $body)) (local.get $cut)))
        (else (i32.const 0)))
      (then
        (return
          (i64.extend_i32_u
            (i64.eq
              (i64.sub (call $first (local.get $body)) (i64.const 1))
              (call $first (local.get $target)))))))
    (return
      (i64.extend_i32_u (i64.eq (call $first (local.get $body)) (call $first (local.get $target)))))
    unreachable)
  (func $contraction (param $a i64) (param $b i64) (param $mark i64) (result i64) (local $split i64)
    (if
      (i64.eq (local.get $mark) (i64.const 0))
      (then
        (if
          (if (result i32)
            (i64.ne (i64.load (call $address (local.get $a))) (i64.const 2))
            (then (i32.const 1))
            (else (i64.ne (i64.load (call $address (call $first (local.get $a)))) (i64.const 3))))
          (then (return (i64.const 0))))
        (return
          (call $replaced
            (call $second (call $first (local.get $a)))
            (call $second (local.get $a))
            (local.get $b)
            (i64.const 0)))))
    (if
      (if (result i32)
        (i64.lt_s (local.get $mark) (i64.const 0))
        (then (i32.const 1))
        (else
          (if (result i32)
            (i64.ge_s (local.get $mark) (call $volume (local.get $a)))
            (then (i32.const 1))
            (else
              (if (result i32)
                (i64.eqz (call $isBinary (i64.load (call $address (local.get $a)))))
                (then (i32.const 1))
                (else
                  (i64.ne
                    (i64.load (call $address (local.get $a)))
                    (i64.load (call $address (local.get $b))))))))))
      (then (return (i64.const 0))))
    (local.set $split (i64.add (i64.const 1) (call $volume (call $first (local.get $a)))))
    (if
      (i64.lt_s (local.get $mark) (local.get $split))
      (then
        (return
          (if (result i64)
            (i32.wrap_i64
              (call $contraction
                (call $first (local.get $a))
                (call $first (local.get $b))
                (i64.sub (local.get $mark) (i64.const 1))))
            (then
              (call $lifted
                (call $second (local.get $a))
                (call $second (local.get $b))
                (i64.const 0)
                (i64.const 0)))
            (else (i64.const 0))))))
    (return
      (if (result i64)
        (i32.wrap_i64
          (call $lifted
            (call $first (local.get $a))
            (call $first (local.get $b))
            (i64.const 0)
            (i64.const 0)))
        (then
          (call $contraction
            (call $second (local.get $a))
            (call $second (local.get $b))
            (i64.sub (local.get $mark) (local.get $split))))
        (else (i64.const 0))))
    unreachable)
  (global $arrival (mut i64) (i64.const 0))
  (func $path (param $entry i64) (param $depth i64) (result i64) (local $steps i64)
    (local $start i64) (local $current i64) (local $i i64) (local $mark i64) (local $next i64)
    (local.set $steps (call $u32))
    (local.set $start (call $literal (local.get $entry) (local.get $depth)))
    (local.set $current (local.get $start))
    (local.set $i (i64.const 0))
    (block $done
      (loop $again
        (br_if $done (i64.ge_s (local.get $i) (local.get $steps)))
        (local.set $mark (call $u32))
        (local.set $next (call $literal (local.get $entry) (local.get $depth)))
        (if
          (i64.eqz (call $contraction (local.get $current) (local.get $next) (local.get $mark)))
          (then unreachable))
        (local.set $current (local.get $next))
        (local.set $i (i64.add (local.get $i) (i64.const 1)))
        (br $again)))
    (global.set $arrival (local.get $current))
    (return (local.get $start)) unreachable)
  (func $demand (param $a i64) (param $expected i64) (param $by i64) (result i64)
    (if
      (i64.eq (local.get $expected) (i64.const 0))
      (then
        (if (i64.ne (i64.load (call $address (local.get $a))) (i64.const 0)) (then unreachable))
        (return (call $first (local.get $a)))))
    (if
      (i64.eqz (call $lifted (local.get $a) (local.get $expected) (local.get $by) (i64.const 0)))
      (then unreachable))
    (return (i64.const 0)) unreachable)
  (func $application (param $body i64) (param $arg i64) (param $expected i64) (result i64)
    (if
      (i64.ne (local.get $expected) (i64.const 0))
      (then
        (if
          (i64.eqz
            (call $replaced (local.get $body) (local.get $arg) (local.get $expected) (i64.const 0)))
          (then unreachable))
        (return (i64.const 0))))
    (if
      (i64.eq (i64.load (call $address (local.get $body))) (i64.const 0))
      (then (return (call $first (local.get $body)))))
    (if
      (i32.eqz
        (if (result i32)
          (i64.eq (i64.load (call $address (local.get $body))) (i64.const 1))
          (then
            (if (result i32)
              (i64.eq (call $first (local.get $body)) (i64.const 0))
              (then (i64.eq (i64.load (call $address (local.get $arg))) (i64.const 0)))
              (else (i32.const 0))))
          (else (i32.const 0))))
      (then unreachable))
    (return (call $first (local.get $arg))) unreachable)
  (func $derive (param $entry i64) (param $depth i64) (param $expected i64) (result i64)
    (local $tag i64) (local $end i64) (local $rank i64) (local $value i64) (local $domainRank i64)
    (local $domain i64) (local $bodyRank i64) (local $bodyType i64) (local $product i64)
    (local $function i64) (local $body i64) (local $theorem i64) (local $source i64)
    (local $middle i64) (local $target i64)
    (local.set $tag (i64.load8_u (call $take (i64.const 1))))
    (local.set $end (call $u32))
    (if (i64.le_u (local.get $end) (global.get $cursor)) (then unreachable))
    (local.set $rank (i64.const 0))
    (if
      (if (result i32)
        (i64.eq (local.get $tag) (i64.const 0))
        (then (i32.const 1))
        (else
          (if (result i32)
            (i64.eq (local.get $tag) (i64.const 1))
            (then (i32.const 1))
            (else (i64.eq (local.get $tag) (i64.const 6))))))
      (then
        (local.set $value (call $payload (local.get $tag)))
        (if (i64.lt_s (local.get $value) (i64.const 0)) (then unreachable))
        (global.set $erased (call $tree (local.get $tag) (local.get $value) (i64.const 0)))
        (if
          (i64.eq (local.get $tag) (i64.const 0))
          (then
            (local.set $rank
              (call $demand
                (call $tree (i64.const 0) (i64.const 0) (i64.const 0))
                (local.get $expected)
                (i64.const 0))))
          (else
            (if
              (i64.eq (local.get $tag) (i64.const 1))
              (then
                (if (i64.ge_s (local.get $value) (local.get $depth)) (then unreachable))
                (local.set $rank
                  (call $demand
                    (i64.load
                      (call $address
                        (i64.sub
                          (i64.sub
                            (i64.add (global.get $context) (local.get $depth))
                            (local.get $value))
                          (i64.const 1))))
                    (local.get $expected)
                    (i64.add (local.get $value) (i64.const 1)))))
              (else
                (if (i64.ge_s (local.get $value) (local.get $entry)) (then unreachable))
                (local.set $rank
                  (call $demand
                    (i64.load (i32.wrap_i64 (call $statementSlot (local.get $value))))
                    (local.get $expected)
                    (i64.const 0))))))))
      (else
        (if
          (if (result i32)
            (i64.eq (local.get $tag) (i64.const 3))
            (then (i32.const 1))
            (else (i64.eq (local.get $tag) (i64.const 4))))
          (then
            (local.set $domainRank (call $derive (local.get $entry) (local.get $depth) (i64.const 0)))
            (local.set $domain (global.get $erased))
            (if (i64.eq (local.get $depth) (global.get $ctxCap))
              (then
                (global.set $ctxCap (call $capacity (local.get $depth)))
                (global.set $context (call $grow (global.get $context) (local.get $depth) (global.get $ctxCap)))))
            (i64.store
              (call $address (i64.add (global.get $context) (local.get $depth)))
              (local.get $domain))
            (if
              (i64.eq (local.get $tag) (i64.const 4))
              (then
                (local.set $bodyRank
                  (call $derive
                    (local.get $entry)
                    (i64.add (local.get $depth) (i64.const 1))
                    (i64.const 0)))
                (local.set $rank
                  (call $demand
                    (call $tree
                      (i64.const 0)
                      (call $productRank (local.get $domainRank) (local.get $bodyRank))
                      (i64.const 0))
                    (local.get $expected)
                    (i64.const 0))))
              (else
                (local.set $bodyType
                  (call $literal (local.get $entry) (i64.add (local.get $depth) (i64.const 1))))
                (drop
                  (call $derive
                    (local.get $entry)
                    (i64.add (local.get $depth) (i64.const 1))
                    (local.get $bodyType)))
                (local.set $rank
                  (call $demand
                    (call $tree (i64.const 4) (local.get $domain) (local.get $bodyType))
                    (local.get $expected)
                    (i64.const 0)))))
            (global.set $erased
              (call $tree (local.get $tag) (local.get $domain) (global.get $erased))))
          (else
            (if
              (if (result i32)
                (i64.eq (local.get $tag) (i64.const 2))
                (then (i32.const 1))
                (else (i64.eq (local.get $tag) (i64.const 7))))
              (then
                (local.set $product (i64.const 0))
                (local.set $function (i64.const 0))
                (if
                  (i64.eq (local.get $tag) (i64.const 2))
                  (then
                    (local.set $domain (call $literal (local.get $entry) (local.get $depth)))
                    (local.set $body
                      (call $literal (local.get $entry) (i64.add (local.get $depth) (i64.const 1))))
                    (local.set $product
                      (call $tree (i64.const 4) (local.get $domain) (local.get $body)))
                    (drop (call $derive (local.get $entry) (local.get $depth) (local.get $product)))
                    (local.set $function (global.get $erased)))
                  (else
                    (local.set $theorem (call $u32))
                    (if
                      (i32.eqz
                        (if (result i32)
                          (i64.ge_s (local.get $theorem) (i64.const 0))
                          (then (i64.lt_s (local.get $theorem) (local.get $entry)))
                          (else (i32.const 0))))
                      (then unreachable))
                    (local.set $product
                      (i64.load (i32.wrap_i64 (call $statementSlot (local.get $theorem)))))
                    (if
                      (i64.ne (i64.load (call $address (local.get $product))) (i64.const 4))
                      (then unreachable))
                    (local.set $function
                      (call $tree (i64.const 6) (local.get $theorem) (i64.const 0)))))
                (drop
                  (call $derive
                    (local.get $entry)
                    (local.get $depth)
                    (call $first (local.get $product))))
                (local.set $rank
                  (call $application
                    (call $second (local.get $product))
                    (global.get $erased)
                    (local.get $expected)))
                (global.set $erased
                  (call $tree (i64.const 2) (local.get $function) (global.get $erased))))
              (else
                (if (i64.ne (local.get $tag) (i64.const 5)) (then unreachable))
                (local.set $source (call $path (local.get $entry) (local.get $depth)))
                (local.set $middle (global.get $arrival))
                (local.set $target (call $path (local.get $entry) (local.get $depth)))
                (if
                  (i64.eqz
                    (call $lifted
                      (local.get $middle)
                      (global.get $arrival)
                      (i64.const 0)
                      (i64.const 0)))
                  (then unreachable))
                (drop (call $derive (local.get $entry) (local.get $depth) (i64.const 0)))
                (if
                  (i64.eqz
                    (call $lifted
                      (global.get $erased)
                      (local.get $target)
                      (i64.const 0)
                      (i64.const 0)))
                  (then unreachable))
                (drop (call $derive (local.get $entry) (local.get $depth) (local.get $source)))
                (local.set $rank
                  (call $demand (local.get $target) (local.get $expected) (i64.const 0)))))))))
    (if (i64.ne (global.get $cursor) (local.get $end)) (then unreachable))
    (return (local.get $rank)) unreachable)
  (global $ctxCap (mut i64) (i64.const 0))
  (global $stmtCap (mut i64) (i64.const 0))
  (func $capacity (param $used i64) (result i64)
    (if (result i64) (i64.eqz (local.get $used))
      (then (i64.const 16)) (else (i64.mul (i64.const 2) (local.get $used)))))
  (func $grow (param $old i64) (param $used i64) (param $cap i64) (result i64) (local $new i64)
    (local.set $new (call $reserve (local.get $cap)))
    (memory.copy (call $address (local.get $new)) (call $address (local.get $old)) (call $address (local.get $used)))
    (local.get $new))
  (func $check (param $bytes i64) (param $streaming i32) (result i32)
    (local $entries i64) (local $entry i64) (local $statement i64)
    (global.set $resource (i32.const 0))
    (if (i64.gt_u (local.get $bytes) (i64.shl (call $arenaWords) (i64.const 3))) (then unreachable))
    (global.set $stream (local.get $streaming))
    (global.set $base (i64.const 0))
    (global.set $cursor (i64.const 0))
    (global.set $limit (local.get $bytes))
    (global.set $free (if (result i64) (local.get $streaming)
      (then (i64.const 8192)) (else (i64.shr_u (i64.add (local.get $bytes) (i64.const 7)) (i64.const 3)))))
    (global.set $ctxCap (i64.const 0))
    (global.set $stmtCap (i64.const 0))
    (if (i64.ne (call $u32) (i64.const 0x33525058)) (then unreachable))
    (local.set $entries (call $u32))
    (block $done
      (loop $again
        (br_if $done (i64.ge_s (local.get $entry) (local.get $entries)))
        (local.set $statement (call $literal (local.get $entry) (i64.const 0)))
        (drop (call $derive (local.get $entry) (i64.const 0) (local.get $statement)))
        (if (i64.eq (local.get $entry) (global.get $stmtCap))
          (then
            (global.set $stmtCap (call $capacity (local.get $entry)))
            (global.set $statements (call $grow (global.get $statements) (local.get $entry) (global.get $stmtCap)))))
        (i64.store (i32.wrap_i64 (call $statementSlot (local.get $entry))) (local.get $statement))
        (local.set $entry (i64.add (local.get $entry) (i64.const 1)))
        (br $again)))
    (if (call $available (i64.const 1)) (then unreachable))
    (i32.const 1))
  (func (export "check") (param $n i32) (result i32) (call $check (i64.extend_i32_u (local.get $n)) (i32.const 0)))
  (func (export "checkStdin") (result i32) (call $check (i64.const 0) (i32.const 1))))
