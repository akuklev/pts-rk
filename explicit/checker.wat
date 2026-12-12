(module
  (memory (export "memory") 1024 1024)
  (func $arenaWords (result i32) (i32.shl (memory.size) (i32.const 14)))
  (global $resource (export "resource") (mut i32) (i32.const 0))
  (global $free (mut i32) (i32.const 0))
  (func $word (param $p i32) (result i32)
    (i32.load (i32.shl (local.get $p) (i32.const 2))))
  (func $put (param $p i32) (param $x i32)
    (i32.store (i32.shl (local.get $p) (i32.const 2)) (local.get $x)))
  (func $reserve (param $count i32) (result i32)
    (local $p i32)
    (if (i32.eqz (if (result i32) (i32.ge_s (local.get $count) (i32.const 0)) (then (i32.le_s
              (local.get $count) (i32.sub (call $arenaWords) (global.get $free)))) (else
            (i32.const 0)))) (then (global.set $resource (i32.const 1)) unreachable))
    (local.set $p (global.get $free))
    (global.set $free (i32.add (global.get $free) (local.get $count)))
    (return (local.get $p))
    unreachable)
  ;; Tag wire codes: SORT=0 VAR=1 APP=2 LAM=3 PI=4 CAST=5 GLOBAL=6 USE=7
  (func $binary (param $tag i32) (result i32)
    (if (result i32) (i32.ge_s (local.get $tag) (i32.const 2)) (then (i32.le_s (local.get $tag)
          (i32.const 4))) (else (i32.const 0))))
  (func $binder (param $tag i32) (result i32)
    (if (if (result i32) (i32.eq (local.get $tag) (i32.const 4)) (then (i32.const 1)) (else
          (i32.eq (local.get $tag) (i32.const 3)))) (then (return (i32.const 1))))
    (return (i32.const 0))
    unreachable)
  (func $first (param $p i32) (result i32)
    (call $word (i32.add (local.get $p) (i32.const 1))))
  (func $second (param $p i32) (result i32)
    (call $word (i32.add (local.get $p) (i32.const 2))))
  (func $volume (param $p i32) (result i32)
    (call $word (i32.add (local.get $p) (i32.const 3))))
  (func $tree (param $tag i32) (param $a i32) (param $b i32) (result i32)
    (local $p i32) (local $size i32)
    (local.set $p (call $reserve (i32.const 4)))
    (local.set $size (i32.const 1))
    (if (call $binary (local.get $tag)) (then
      (if (i32.eqz (i32.lt_s (call $volume (local.get $a)) (i32.sub (i32.const 2147483647) (call $volume
                (local.get $b))))) (then (global.set $resource (i32.const 1)) unreachable))
      (local.set $size (i32.add (local.get $size) (i32.add (call $volume (local.get $a)) (call $volume
              (local.get $b)))))
    ))
    (call $put (local.get $p) (local.get $tag))
    (call $put (i32.add (local.get $p) (i32.const 1)) (local.get $a))
    (call $put (i32.add (local.get $p) (i32.const 2)) (local.get $b))
    (call $put (i32.add (local.get $p) (i32.const 3)) (local.get $size))
    (return (local.get $p))
    unreachable)
  (func $compareDigits (param $a i32) (param $b i32) (result i32)
    (local $i i32) (local $delta i32)
    (if (i32.ne (call $word (local.get $a)) (call $word (local.get $b))) (then (return (i32.sub
            (call $word (local.get $a)) (call $word (local.get $b))))))
    (local.set $i (i32.const 1))
    (block $done (loop $again (br_if $done (i32.eqz (i32.le_s (local.get $i) (call $word
                (local.get $a)))))
      (local.set $delta (i32.sub (call $word (i32.add (local.get $a) (local.get $i))) (call $word
            (i32.add (local.get $b) (local.get $i)))))
      (if (i32.ne (local.get $delta) (i32.const 0)) (then (return (local.get $delta))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
    (br $again)))
    (return (i32.const 0))
    unreachable)
  (global $cursor (mut i32) (i32.const 0))
  (global $limit (mut i32) (i32.const 0))
  (global $ranks (mut i32) (i32.const 0))
  (global $rankCount (mut i32) (i32.const 0))
  (global $signature (mut i32) (i32.const 0))
  (global $previous (mut i32) (i32.const 0))
  (global $context (mut i32) (i32.const 0))
  (global $erased (mut i32) (i32.const 0))
  (func $readWord (result i32)
    (local $value i32)
    (if (i32.eqz (i32.lt_s (global.get $cursor) (global.get $limit))) (then unreachable))
    (local.set $value (call $word (global.get $cursor)))
    (global.set $cursor (i32.add (global.get $cursor) (i32.const 1)))
    (return (local.get $value))
    unreachable)
  (func $successor (param $a i32) (param $b i32) (result i32)
    (local $i i32) (local $j i32)
    (local.set $i (call $word (local.get $a)))
    (local.set $j (call $word (local.get $b)))
    (block $done (loop $again (br_if $done (i32.eqz (if (result i32) (i32.gt_s (local.get $i)
                (i32.const 0)) (then (i32.eq (call $word (i32.add (local.get $a) (local.get $i)))
                  (i32.const 255))) (else (i32.const 0)))))
      (if (if (result i32) (i32.eq (local.get $j) (i32.const 0)) (then (i32.const 1)) (else
            (i32.ne (call $word (i32.add (local.get $b) (local.get $j))) (i32.const 1)))) (then
          (return (i32.const 0))))
      (local.set $i (i32.sub (local.get $i) (i32.const 1)))
      (local.set $j (i32.sub (local.get $j) (i32.const 1)))
    (br $again)))
    (if (i32.eq (local.get $i) (i32.const 0)) (then (return (if (result i32) (i32.eq (local.get $j)
              (i32.const 1)) (then (i32.eq (call $word (i32.add (local.get $b) (i32.const 1)))
                (i32.const 1))) (else (i32.const 0))))))
    (if (if (result i32) (i32.ne (local.get $j) (local.get $i)) (then (i32.const 1)) (else
          (i32.ne (i32.add (call $word (i32.add (local.get $a) (local.get $i))) (i32.const 1))
            (call $word (i32.add (local.get $b) (local.get $j)))))) (then (return (i32.const 0))))
    (local.set $i (i32.sub (local.get $i) (i32.const 1)))
    (block $done (loop $again (br_if $done (i32.eqz (i32.gt_s (local.get $i) (i32.const 0))))
      (if (i32.ne (call $word (i32.add (local.get $a) (local.get $i))) (call $word (i32.add
              (local.get $b) (local.get $i)))) (then (return (i32.const 0))))
      (local.set $i (i32.sub (local.get $i) (i32.const 1)))
    (br $again)))
    (return (i32.const 1))
    unreachable)
  (func $dictionary
    (local $i i32) (local $last i32) (local $digits i32) (local $length i32) (local $j i32)
      (local $digit i32)
    (global.set $rankCount (call $readWord))
    (if (i32.eqz (if (result i32) (i32.gt_s (global.get $rankCount) (i32.const 0)) (then
            (i32.le_s (global.get $rankCount) (i32.sub (global.get $limit) (global.get $cursor))))
          (else (i32.const 0)))) (then unreachable))
    (global.set $ranks (call $reserve (global.get $rankCount)))
    (local.set $i (i32.const 0))
    (local.set $last (i32.const 0))
    (block $done (loop $again (br_if $done (i32.eqz (i32.lt_s (local.get $i) (global.get $rankCount))))
      (local.set $digits (global.get $cursor))
      (local.set $length (call $readWord))
      (if (i32.eqz (if (result i32) (i32.ge_s (local.get $length) (i32.const 0)) (then (i32.le_s
                (local.get $length) (i32.sub (global.get $limit) (global.get $cursor)))) (else
              (i32.const 0)))) (then unreachable))
      (local.set $j (i32.const 0))
      (block $done (loop $again (br_if $done (i32.eqz (i32.lt_s (local.get $j) (local.get $length))))
        (local.set $digit (call $readWord))
        (if (i32.eqz (if (result i32) (i32.ge_s (local.get $digit) (i32.const 1)) (then (i32.le_s
                  (local.get $digit) (i32.const 255))) (else (i32.const 0)))) (then unreachable))
        (local.set $j (i32.add (local.get $j) (i32.const 1)))
      (br $again)))
      (if (i32.eq (local.get $i) (i32.const 0)) (then (if (i32.eqz (i32.eq (local.get $length)
                (i32.const 0))) (then unreachable))))
      (if (i32.gt_s (local.get $i) (i32.const 0)) (then
        (if (i32.eqz (i32.lt_s (call $compareDigits (local.get $last) (local.get $digits))
              (i32.const 0))) (then unreachable))
        (if (call $successor (local.get $last) (local.get $digits)) (then (call $put (i32.sub
                (i32.add (global.get $ranks) (local.get $i)) (i32.const 1)) (local.get $i))))
      ))
      (call $put (i32.add (global.get $ranks) (local.get $i)) (i32.const 0))
      (local.set $last (local.get $digits))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
    (br $again)))
    )
  (func $productRank (param $a i32) (param $b i32) (result i32)
    (local $next i32)
    (if (i32.lt_s (local.get $a) (local.get $b)) (then (return (local.get $b))))
    (local.set $next (call $word (i32.add (global.get $ranks) (local.get $a))))
    (if (i32.eqz (i32.ne (local.get $next) (i32.const 0))) (then unreachable))
    (return (local.get $next))
    unreachable)
  (func $literal (param $depth i32) (result i32)
    (local $tag i32) (local $end i32) (local $a i32) (local $b i32)
    (local.set $tag (call $readWord))
    (local.set $end (call $readWord))
    (if (i32.eqz (if (result i32) (i32.gt_s (local.get $end) (global.get $cursor)) (then
            (i32.le_s (local.get $end) (global.get $limit))) (else (i32.const 0)))) (then unreachable))
    (local.set $a (i32.const 0))
    (local.set $b (i32.const 0))
    (if (call $binary (local.get $tag)) (then
      (local.set $a (call $literal (local.get $depth)))
      (local.set $b (call $literal (i32.add (local.get $depth) (call $binder (local.get $tag)))))
      ) (else
      (local.set $a (call $readWord))
      (if (i32.eqz (i32.ge_s (local.get $a) (i32.const 0))) (then unreachable))
      (if (i32.eqz (if (result i32) (if (result i32) (i32.eq (local.get $tag) (i32.const 0))
              (then (i32.lt_s (local.get $a) (global.get $rankCount))) (else (i32.const 0)))
            (then (i32.const 1)) (else (if (result i32) (if (result i32) (i32.eq (local.get $tag)
                    (i32.const 1)) (then (i32.lt_s (local.get $a) (local.get $depth))) (else
                    (i32.const 0))) (then (i32.const 1)) (else (if (result i32) (i32.eq
                      (local.get $tag) (i32.const 6)) (then (i32.lt_s (local.get $a) (global.get $previous)))
                    (else (i32.const 0)))))))) (then unreachable))
    ))
    (if (i32.eqz (i32.eq (global.get $cursor) (local.get $end))) (then unreachable))
    (return (call $tree (local.get $tag) (local.get $a) (local.get $b)))
    unreachable)
  (func $lifted (param $a i32) (param $b i32) (param $by i32) (param $cut i32) (result i32)
    (local $tag i32)
    (if (if (result i32) (i32.ne (call $volume (local.get $a)) (call $volume (local.get $b)))
        (then (i32.const 1)) (else (i32.ne (call $word (local.get $a)) (call $word (local.get $b)))))
      (then (return (i32.const 0))))
    (local.set $tag (call $word (local.get $a)))
    (if (call $binary (local.get $tag)) (then (return (if (result i32) (call $lifted (call $first
                (local.get $a)) (call $first (local.get $b)) (local.get $by) (local.get $cut))
            (then (call $lifted (call $second (local.get $a)) (call $second (local.get $b))
                (local.get $by) (i32.add (local.get $cut) (call $binder (local.get $tag)))))
            (else (i32.const 0))))))
    (if (if (result i32) (i32.eq (local.get $tag) (i32.const 1)) (then (i32.ge_s (call $first
              (local.get $a)) (local.get $cut))) (else (i32.const 0))) (then (return (i32.eq
            (i32.add (call $first (local.get $a)) (local.get $by)) (call $first (local.get $b))))))
    (return (i32.eq (call $first (local.get $a)) (call $first (local.get $b))))
    unreachable)
  (func $replaced (param $body i32) (param $arg i32) (param $target i32) (param $cut i32) (result i32)
    (local $tag i32)
    (if (i32.gt_s (call $volume (local.get $body)) (call $volume (local.get $target))) (then
        (return (i32.const 0))))
    (local.set $tag (call $word (local.get $body)))
    (if (if (result i32) (i32.eq (local.get $tag) (i32.const 1)) (then (i32.eq (call $first
              (local.get $body)) (local.get $cut))) (else (i32.const 0))) (then (return (call $lifted
            (local.get $arg) (local.get $target) (local.get $cut) (i32.const 0)))))
    (if (i32.ne (local.get $tag) (call $word (local.get $target))) (then (return (i32.const 0))))
    (if (call $binary (local.get $tag)) (then (return (if (result i32) (call $replaced (call $first
                (local.get $body)) (local.get $arg) (call $first (local.get $target)) (local.get $cut))
            (then (call $replaced (call $second (local.get $body)) (local.get $arg) (call $second
                  (local.get $target)) (i32.add (local.get $cut) (call $binder (local.get $tag)))))
            (else (i32.const 0))))))
    (if (if (result i32) (i32.eq (local.get $tag) (i32.const 1)) (then (i32.gt_s (call $first
              (local.get $body)) (local.get $cut))) (else (i32.const 0))) (then (return (i32.eq
            (i32.sub (call $first (local.get $body)) (i32.const 1)) (call $first (local.get $target))))))
    (return (i32.eq (call $first (local.get $body)) (call $first (local.get $target))))
    unreachable)
  (func $contraction (param $a i32) (param $b i32) (param $mark i32) (result i32)
    (local $split i32)
    (if (i32.eq (local.get $mark) (i32.const 0)) (then
      (if (if (result i32) (i32.ne (call $word (local.get $a)) (i32.const 2)) (then (i32.const 1))
          (else (i32.ne (call $word (call $first (local.get $a))) (i32.const 3)))) (then (return
            (i32.const 0))))
      (return (call $replaced (call $second (call $first (local.get $a))) (call $second
            (local.get $a)) (local.get $b) (i32.const 0)))
    ))
    (if (if (result i32) (i32.lt_s (local.get $mark) (i32.const 0)) (then (i32.const 1)) (else
          (if (result i32) (i32.ge_s (local.get $mark) (call $volume (local.get $a))) (then
              (i32.const 1)) (else (if (result i32) (i32.eqz (call $binary (call $word (local.get $a))))
                (then (i32.const 1)) (else (i32.ne (call $word (local.get $a)) (call $word
                      (local.get $b))))))))) (then (return (i32.const 0))))
    (local.set $split (i32.add (i32.const 1) (call $volume (call $first (local.get $a)))))
    (if (i32.lt_s (local.get $mark) (local.get $split)) (then (return (if (result i32) (call $contraction
              (call $first (local.get $a)) (call $first (local.get $b)) (i32.sub (local.get $mark)
                (i32.const 1))) (then (call $lifted (call $second (local.get $a)) (call $second
                  (local.get $b)) (i32.const 0) (i32.const 0))) (else (i32.const 0))))))
    (return (if (result i32) (call $lifted (call $first (local.get $a)) (call $first (local.get $b))
          (i32.const 0) (i32.const 0)) (then (call $contraction (call $second (local.get $a))
            (call $second (local.get $b)) (i32.sub (local.get $mark) (local.get $split)))) (else
          (i32.const 0))))
    unreachable)
  (global $arrival (mut i32) (i32.const 0))
  (func $path (param $depth i32) (result i32)
    (local $steps i32) (local $start i32) (local $current i32) (local $i i32) (local $mark i32)
      (local $next i32)
    (local.set $steps (call $readWord))
    (if (i32.eqz (if (result i32) (i32.ge_s (local.get $steps) (i32.const 0)) (then (i32.le_s
              (local.get $steps) (i32.sub (global.get $limit) (global.get $cursor)))) (else
            (i32.const 0)))) (then unreachable))
    (local.set $start (call $literal (local.get $depth)))
    (local.set $current (local.get $start))
    (local.set $i (i32.const 0))
    (block $done (loop $again (br_if $done (i32.eqz (i32.lt_s (local.get $i) (local.get $steps))))
      (local.set $mark (call $readWord))
      (local.set $next (call $literal (local.get $depth)))
      (if (i32.eqz (call $contraction (local.get $current) (local.get $next) (local.get $mark)))
        (then unreachable))
      (local.set $current (local.get $next))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
    (br $again)))
    (global.set $arrival (local.get $current))
    (return (local.get $start))
    unreachable)
  (func $demand (param $a i32) (param $expected i32) (param $by i32) (result i32)
    (if (i32.eq (local.get $expected) (i32.const 0)) (then
      (if (i32.eqz (i32.eq (call $word (local.get $a)) (i32.const 0))) (then unreachable))
      (return (call $first (local.get $a)))
    ))
    (if (i32.eqz (call $lifted (local.get $a) (local.get $expected) (local.get $by) (i32.const 0)))
      (then unreachable))
    (return (i32.const 0))
    unreachable)
  (func $application (param $body i32) (param $arg i32) (param $expected i32) (result i32)
    (if (i32.ne (local.get $expected) (i32.const 0)) (then
      (if (i32.eqz (call $replaced (local.get $body) (local.get $arg) (local.get $expected)
            (i32.const 0))) (then unreachable))
      (return (i32.const 0))
    ))
    (if (i32.eq (call $word (local.get $body)) (i32.const 0)) (then (return (call $first
            (local.get $body)))))
    (if (i32.eqz (if (result i32) (i32.eq (call $word (local.get $body)) (i32.const 1)) (then (if
              (result i32) (i32.eq (call $first (local.get $body)) (i32.const 0)) (then (i32.eq
                  (call $word (local.get $arg)) (i32.const 0))) (else (i32.const 0)))) (else
            (i32.const 0)))) (then unreachable))
    (return (call $first (local.get $arg)))
    unreachable)
  (func $derive (param $depth i32) (param $expected i32) (result i32)
    (local $tag i32) (local $end i32) (local $rank i32) (local $value i32) (local $domainRank i32)
      (local $domain i32) (local $bodyRank i32) (local $bodyType i32) (local $product i32) (local $function i32)
      (local $body i32) (local $theorem i32) (local $source i32) (local $middle i32) (local $target i32)
    (local.set $tag (call $readWord))
    (local.set $end (call $readWord))
    (if (i32.eqz (if (result i32) (i32.gt_s (local.get $end) (global.get $cursor)) (then
            (i32.le_s (local.get $end) (global.get $limit))) (else (i32.const 0)))) (then unreachable))
    (local.set $rank (i32.const 0))
    (if (if (result i32) (i32.eq (local.get $tag) (i32.const 0)) (then (i32.const 1)) (else (if
            (result i32) (i32.eq (local.get $tag) (i32.const 1)) (then (i32.const 1)) (else
              (i32.eq (local.get $tag) (i32.const 6)))))) (then
      (local.set $value (call $readWord))
      (if (i32.eqz (i32.ge_s (local.get $value) (i32.const 0))) (then unreachable))
      (global.set $erased (call $tree (local.get $tag) (local.get $value) (i32.const 0)))
      (if (i32.eq (local.get $tag) (i32.const 0)) (then
        (if (i32.eqz (i32.lt_s (local.get $value) (global.get $rankCount))) (then unreachable))
        (local.set $rank (call $demand (call $tree (i32.const 0) (i32.const 0) (i32.const 0))
            (local.get $expected) (i32.const 0)))
        ) (else
          (if (i32.eq (local.get $tag) (i32.const 1)) (then
        (if (i32.eqz (i32.lt_s (local.get $value) (local.get $depth))) (then unreachable))
        (local.set $rank (call $demand (call $word (i32.sub (i32.sub (i32.add (global.get $context)
                    (local.get $depth)) (local.get $value)) (i32.const 1))) (local.get $expected)
            (i32.add (local.get $value) (i32.const 1))))
        ) (else
        (if (i32.eqz (i32.lt_s (local.get $value) (global.get $previous))) (then unreachable))
        (local.set $rank (call $demand (call $word (i32.add (global.get $signature) (local.get $value)))
            (local.get $expected) (i32.const 0)))
      ))))
      ) (else
        (if (if (result i32) (i32.eq (local.get $tag) (i32.const 3)) (then (i32.const 1)) (else
              (i32.eq (local.get $tag) (i32.const 4)))) (then
      (local.set $domainRank (call $derive (local.get $depth) (i32.const 0)))
      (local.set $domain (global.get $erased))
      (call $put (i32.add (global.get $context) (local.get $depth)) (local.get $domain))
      (if (i32.eq (local.get $tag) (i32.const 4)) (then
        (local.set $bodyRank (call $derive (i32.add (local.get $depth) (i32.const 1)) (i32.const 0)))
        (local.set $rank (call $demand (call $tree (i32.const 0) (call $productRank (local.get $domainRank)
                (local.get $bodyRank)) (i32.const 0)) (local.get $expected) (i32.const 0)))
        ) (else
        (local.set $bodyType (call $literal (i32.add (local.get $depth) (i32.const 1))))
        (drop (call $derive (i32.add (local.get $depth) (i32.const 1)) (local.get $bodyType)))
        (local.set $rank (call $demand (call $tree (i32.const 4) (local.get $domain) (local.get $bodyType))
            (local.get $expected) (i32.const 0)))
      ))
      (global.set $erased (call $tree (local.get $tag) (local.get $domain) (global.get $erased)))
      ) (else
        (if (if (result i32) (i32.eq (local.get $tag) (i32.const 2)) (then (i32.const 1)) (else
              (i32.eq (local.get $tag) (i32.const 7)))) (then
      (local.set $product (i32.const 0))
      (local.set $function (i32.const 0))
      (if (i32.eq (local.get $tag) (i32.const 2)) (then
        (local.set $domain (call $literal (local.get $depth)))
        (local.set $body (call $literal (i32.add (local.get $depth) (i32.const 1))))
        (local.set $product (call $tree (i32.const 4) (local.get $domain) (local.get $body)))
        (drop (call $derive (local.get $depth) (local.get $product)))
        (local.set $function (global.get $erased))
        ) (else
        (local.set $theorem (call $readWord))
        (if (i32.eqz (if (result i32) (i32.ge_s (local.get $theorem) (i32.const 0)) (then
                (i32.lt_s (local.get $theorem) (global.get $previous))) (else (i32.const 0))))
          (then unreachable))
        (local.set $product (call $word (i32.add (global.get $signature) (local.get $theorem))))
        (if (i32.eqz (i32.eq (call $word (local.get $product)) (i32.const 4))) (then unreachable))
        (local.set $function (call $tree (i32.const 6) (local.get $theorem) (i32.const 0)))
      ))
      (drop (call $derive (local.get $depth) (call $first (local.get $product))))
      (local.set $rank (call $application (call $second (local.get $product)) (global.get $erased)
          (local.get $expected)))
      (global.set $erased (call $tree (i32.const 2) (local.get $function) (global.get $erased)))
      ) (else
      (if (i32.eqz (i32.eq (local.get $tag) (i32.const 5))) (then unreachable))
      (local.set $source (call $path (local.get $depth)))
      (local.set $middle (global.get $arrival))
      (local.set $target (call $path (local.get $depth)))
      (if (i32.eqz (call $lifted (local.get $middle) (global.get $arrival) (i32.const 0)
            (i32.const 0))) (then unreachable))
      (drop (call $derive (local.get $depth) (i32.const 0)))
      (if (i32.eqz (call $lifted (global.get $erased) (local.get $target) (i32.const 0)
            (i32.const 0))) (then unreachable))
      (drop (call $derive (local.get $depth) (local.get $source)))
      (local.set $rank (call $demand (local.get $target) (local.get $expected) (i32.const 0)))
    ))))))
    (if (i32.eqz (i32.eq (global.get $cursor) (local.get $end))) (then unreachable))
    (return (local.get $rank))
    unreachable)
  (func $check (export "check") (param $bytes i32) (result i32)
    (local $entries i32) (local $statement i32)
    (global.set $resource (i32.const 0))
    (if (i32.eqz (if (result i32) (i32.ge_s (local.get $bytes) (i32.const 12)) (then (if (result i32)
              (i32.eq (i32.rem_s (local.get $bytes) (i32.const 4)) (i32.const 0)) (then (i32.le_s
                  (local.get $bytes) (i32.shl (call $arenaWords) (i32.const 2)))) (else (i32.const 0)))) (else
            (i32.const 0)))) (then unreachable))
    (global.set $cursor (i32.const 0))
    (global.set $limit (i32.div_s (local.get $bytes) (i32.const 4)))
    (global.set $free (global.get $limit))
    (if (i32.eqz (i32.eq (call $readWord) (i32.const 827478104))) (then unreachable))
    (call $dictionary)
    (local.set $entries (call $readWord))
    (if (i32.eqz (if (result i32) (i32.ge_s (local.get $entries) (i32.const 0)) (then (i32.le_s
              (local.get $entries) (i32.sub (global.get $limit) (global.get $cursor)))) (else
            (i32.const 0)))) (then unreachable))
    (global.set $signature (call $reserve (local.get $entries)))
    (global.set $context (call $reserve (global.get $limit)))
    (global.set $previous (i32.const 0))
    (block $done (loop $again (br_if $done (i32.eqz (i32.lt_s (global.get $previous) (local.get $entries))))
      (local.set $statement (call $literal (i32.const 0)))
      (drop (call $derive (i32.const 0) (local.get $statement)))
      (call $put (i32.add (global.get $signature) (global.get $previous)) (local.get $statement))
      (global.set $previous (i32.add (global.get $previous) (i32.const 1)))
    (br $again)))
    (if (i32.eqz (i32.eq (global.get $cursor) (global.get $limit))) (then unreachable))
    (return (i32.const 1))
    unreachable))
