(module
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
  (func $byte (param $at i64) (result i64) (i64.load8_u (i32.wrap_i64 (local.get $at))))
  (global $cursor (mut i64) (i64.const 0))
  (global $limit (mut i64) (i64.const 0))
  (global $context (mut i64) (i64.const 0))
  (global $room (mut i64) (i64.const 0))
  (global $inferred (mut i64) (i64.const 0))
  (global $kindRank (mut i64) (i64.const 0))
  (global $outputStart (mut i64) (i64.const 0))
  (func $octet (result i64) (local $at i64)
    (if (i64.ge_s (global.get $cursor) (global.get $limit)) (then unreachable))
    (local.set $at (global.get $cursor))
    (global.set $cursor (i64.add (global.get $cursor) (i64.const 1)))
    (return (call $byte (local.get $at))))
  (func $native (param $depth i64) (result i64) (local $tag i64) (local $rank i64) (local $x i64)
    (local $lo i64) (local $mid i64) (local $hi i64) (local $top i64) (local $index i64)
    (local $a i64) (local $b i64)
    (local.set $tag (call $octet))
    (if
      (i64.eq (local.get $tag) (i64.const 0))
      (then
        (local.set $x (call $octet))
        (block $done
          (loop $again
            (br_if $done (i64.eqz (local.get $x)))
            (if
              (i64.gt_s
                (local.get $rank)
                (i64.div_s (i64.sub (i64.const 0x7fff_ffff_ffff_ffff) (local.get $x)) (i64.const 255)))
              (then unreachable))
            (local.set $rank (i64.add (i64.mul (local.get $rank) (i64.const 255)) (local.get $x)))
            (local.set $x (call $octet))
            (br $again)))
        (return (call $tree (i64.const 0) (local.get $rank) (i64.const 0)))))
    (if
      (i64.eq (local.get $tag) (i64.const 1))
      (then
        (local.set $lo (call $octet))
        (local.set $mid (call $octet))
        (local.set $hi (call $octet))
        (local.set $top (call $octet))
        (local.set $index
          (i64.or
            (i64.or (local.get $lo) (i64.shl (local.get $mid) (i64.const 8)))
            (i64.or
              (i64.shl (local.get $hi) (i64.const 16))
              (i64.shl (local.get $top) (i64.const 24)))))
        (if (i64.ge_s (local.get $index) (local.get $depth)) (then unreachable))
        (return (call $tree (i64.const 1) (local.get $index) (i64.const 0)))))
    (if (i64.eqz (call $isBinary (local.get $tag))) (then unreachable))
    (local.set $a (call $native (local.get $depth)))
    (local.set $b
      (call $native
        (i64.add (local.get $depth) (i64.extend_i32_u (i64.ne (local.get $tag) (i64.const 2))))))
    (return (call $tree (local.get $tag) (local.get $a) (local.get $b))) unreachable)
  (func $rebuild (param $p i64) (param $a i64) (param $b i64) (result i64)
    (if
      (if (result i32)
        (i64.eq (call $first (local.get $p)) (local.get $a))
        (then (i64.eq (call $second (local.get $p)) (local.get $b)))
        (else (i32.const 0)))
      (then (return (local.get $p))))
    (return (call $tree (i64.load (call $address (local.get $p))) (local.get $a) (local.get $b)))
    unreachable)
  (func $lift (param $p i64) (param $cut i64) (param $by i64) (result i64) (local $tag i64)
    (if (i64.eq (local.get $by) (i64.const 0)) (then (return (local.get $p))))
    (local.set $tag (i64.load (call $address (local.get $p))))
    (if
      (if (result i32)
        (i64.eq (local.get $tag) (i64.const 1))
        (then (i64.ge_s (call $first (local.get $p)) (local.get $cut)))
        (else (i32.const 0)))
      (then
        (return
          (call $tree
            (i64.const 1)
            (i64.add (call $first (local.get $p)) (local.get $by))
            (i64.const 0)))))
    (if (i64.eqz (call $isBinary (local.get $tag))) (then (return (local.get $p))))
    (return
      (call $rebuild
        (local.get $p)
        (call $lift (call $first (local.get $p)) (local.get $cut) (local.get $by))
        (call $lift
          (call $second (local.get $p))
          (i64.add (local.get $cut) (i64.extend_i32_u (i64.ne (local.get $tag) (i64.const 2))))
          (local.get $by))))
    unreachable)
  (func $substitute (param $p i64) (param $arg i64) (param $cut i64) (result i64) (local $tag i64)
    (local.set $tag (i64.load (call $address (local.get $p))))
    (if
      (if (result i32)
        (i64.eq (local.get $tag) (i64.const 1))
        (then (i64.eq (call $first (local.get $p)) (local.get $cut)))
        (else (i32.const 0)))
      (then (return (call $lift (local.get $arg) (i64.const 0) (local.get $cut)))))
    (if
      (if (result i32)
        (i64.eq (local.get $tag) (i64.const 1))
        (then (i64.gt_s (call $first (local.get $p)) (local.get $cut)))
        (else (i32.const 0)))
      (then
        (return
          (call $tree
            (i64.const 1)
            (i64.sub (call $first (local.get $p)) (i64.const 1))
            (i64.const 0)))))
    (if (i64.eqz (call $isBinary (local.get $tag))) (then (return (local.get $p))))
    (return
      (call $rebuild
        (local.get $p)
        (call $substitute (call $first (local.get $p)) (local.get $arg) (local.get $cut))
        (call $substitute
          (call $second (local.get $p))
          (local.get $arg)
          (i64.add (local.get $cut) (i64.extend_i32_u (i64.ne (local.get $tag) (i64.const 2)))))))
    unreachable)
  (func $equal (param $a i64) (param $b i64) (result i64)
    (if (i64.eq (local.get $a) (local.get $b)) (then (return (i64.const 1))))
    (if
      (if (result i32)
        (i64.ne (call $volume (local.get $a)) (call $volume (local.get $b)))
        (then (i32.const 1))
        (else
          (i64.ne (i64.load (call $address (local.get $a))) (i64.load (call $address (local.get $b))))))
      (then (return (i64.const 0))))
    (if
      (i64.eqz (call $isBinary (i64.load (call $address (local.get $a)))))
      (then
        (return (i64.extend_i32_u (i64.eq (call $first (local.get $a)) (call $first (local.get $b)))))))
    (return
      (if (result i64)
        (i32.wrap_i64 (call $equal (call $first (local.get $a)) (call $first (local.get $b))))
        (then (call $equal (call $second (local.get $a)) (call $second (local.get $b))))
        (else (i64.const 0))))
    unreachable)
  (func $redex (param $p i64) (result i64) (local $tag i64) (local $left i64) (local $right i64)
    (local.set $tag (i64.load (call $address (local.get $p))))
    (if (i64.eqz (call $isBinary (local.get $tag))) (then (return (i64.const -1))))
    (if
      (if (result i32)
        (i64.eq (local.get $tag) (i64.const 2))
        (then (i64.eq (i64.load (call $address (call $first (local.get $p)))) (i64.const 3)))
        (else (i32.const 0)))
      (then (return (i64.const 0))))
    (local.set $left (call $redex (call $first (local.get $p))))
    (if
      (i64.ge_s (local.get $left) (i64.const 0))
      (then (return (i64.add (i64.const 1) (local.get $left)))))
    (local.set $right (call $redex (call $second (local.get $p))))
    (if (i64.lt_s (local.get $right) (i64.const 0)) (then (return (i64.const -1))))
    (return
      (i64.add (i64.add (i64.const 1) (call $volume (call $first (local.get $p)))) (local.get $right)))
    unreachable)
  (func $contract (param $p i64) (param $mark i64) (result i64) (local $split i64)
    (if
      (i64.eq (local.get $mark) (i64.const 0))
      (then
        (return
          (call $substitute
            (call $second (call $first (local.get $p)))
            (call $second (local.get $p))
            (i64.const 0)))))
    (local.set $split (i64.add (i64.const 1) (call $volume (call $first (local.get $p)))))
    (if
      (i64.lt_s (local.get $mark) (local.get $split))
      (then
        (return
          (call $rebuild
            (local.get $p)
            (call $contract (call $first (local.get $p)) (i64.sub (local.get $mark) (i64.const 1)))
            (call $second (local.get $p))))))
    (return
      (call $rebuild
        (local.get $p)
        (call $first (local.get $p))
        (call $contract (call $second (local.get $p)) (i64.sub (local.get $mark) (local.get $split)))))
    unreachable)
  (global $arrival (mut i64) (i64.const 0))
  (func $journey (param $start i64) (result i64) (local $path i64) (local $link i64)
    (local $current i64) (local $steps i64) (local $cell i64) (local $mark i64)
    (local.set $path (call $reserve (i64.const 2)))
    (local.set $link (i64.add (local.get $path) (i64.const 1)))
    (local.set $current (local.get $start))
    (local.set $steps (i64.const 0))
    (block $done
      (loop $again
        (br_if $done (i32.eqz (i32.const 1)))
        (local.set $cell (call $reserve (i64.const 3)))
        (i64.store (call $address (local.get $link)) (local.get $cell))
        (i64.store (call $address (local.get $cell)) (local.get $current))
        (local.set $mark (call $redex (local.get $current)))
        (if (i64.lt_s (local.get $mark) (i64.const 0)) (then (br $done)))
        (i64.store (call $address (i64.add (local.get $cell) (i64.const 1))) (local.get $mark))
        (local.set $link (i64.add (local.get $cell) (i64.const 2)))
        (local.set $current (call $contract (local.get $current) (local.get $mark)))
        (local.set $steps (i64.add (local.get $steps) (i64.const 1)))
        (br $again)))
    (i64.store (call $address (local.get $path)) (local.get $steps))
    (global.set $arrival (local.get $current))
    (return (local.get $path)) unreachable)
  (func $proof (param $tag i64) (param $a i64) (param $b i64) (param $c i64) (param $d i64)
    (result i64) (local $p i64)
    (local.set $p (call $reserve (i64.const 5)))
    (i64.store (call $address (local.get $p)) (local.get $tag))
    (i64.store offset=8 (call $address (local.get $p)) (local.get $a))
    (i64.store offset=16 (call $address (local.get $p)) (local.get $b))
    (i64.store offset=24 (call $address (local.get $p)) (local.get $c))
    (i64.store (call $address (i64.add (local.get $p) (i64.const 4))) (local.get $d))
    (return (local.get $p)) unreachable)
  (func $convert (param $e i64) (param $source i64) (param $target i64) (param $depth i64)
    (result i64) (local $left i64) (local $middle i64) (local $right i64) (local $typeProof i64)
    (if
      (i32.wrap_i64 (call $equal (local.get $source) (local.get $target)))
      (then (return (local.get $e))))
    (local.set $left (call $journey (local.get $source)))
    (local.set $middle (global.get $arrival))
    (local.set $right (call $journey (local.get $target)))
    (if (i64.eqz (call $equal (local.get $middle) (global.get $arrival))) (then unreachable))
    (local.set $typeProof (call $asType (local.get $target) (local.get $depth)))
    (return
      (call $proof
        (i64.const 6)
        (local.get $left)
        (local.get $right)
        (local.get $typeProof)
        (local.get $e)))
    unreachable)
  (func $asType (param $raw i64) (param $depth i64) (result i64) (local $e i64) (local $type i64)
    (local $left i64) (local $normal i64) (local $right i64)
    (local.set $e (call $infer (local.get $raw) (local.get $depth)))
    (local.set $type (global.get $inferred))
    (if
      (i64.eq (i64.load (call $address (local.get $type))) (i64.const 0))
      (then (global.set $kindRank (call $first (local.get $type))) (return (local.get $e))))
    (local.set $left (call $journey (local.get $type)))
    (local.set $normal (global.get $arrival))
    (if (i64.ne (i64.load (call $address (local.get $normal))) (i64.const 0)) (then unreachable))
    (local.set $right (call $journey (local.get $normal)))
    (global.set $kindRank (call $first (local.get $normal)))
    (return
      (call $proof
        (i64.const 6)
        (local.get $left)
        (local.get $right)
        (local.get $normal)
        (local.get $e)))
    unreachable)
  (func $bind (param $depth i64) (param $domain i64) (local $grown i64) (local $i i64)
    (if
      (i64.eq (local.get $depth) (global.get $room))
      (then
        (local.set $grown (call $reserve (i64.mul (i64.const 2) (global.get $room))))
        (local.set $i (i64.const 0))
        (block $done
          (loop $again
            (br_if $done (i64.ge_s (local.get $i) (global.get $room)))
            (i64.store
              (call $address (i64.add (local.get $grown) (local.get $i)))
              (i64.load (call $address (i64.add (global.get $context) (local.get $i)))))
            (local.set $i (i64.add (local.get $i) (i64.const 1)))
            (br $again)))
        (global.set $room (i64.add (global.get $room) (global.get $room)))
        (global.set $context (local.get $grown))))
    (i64.store (call $address (i64.add (global.get $context) (local.get $depth))) (local.get $domain)))
  (func $infer (param $raw i64) (param $depth i64) (result i64) (local $tag i64) (local $a i64)
    (local $b i64) (local $domain i64) (local $domainRank i64) (local $body i64)
    (local $annotation i64) (local $rank i64) (local $function i64) (local $product i64)
    (local $old i64) (local $argument i64) (local $checked i64)
    (local.set $tag (i64.load (call $address (local.get $raw))))
    (local.set $a (call $first (local.get $raw)))
    (local.set $b (call $second (local.get $raw)))
    (if
      (i64.eq (local.get $tag) (i64.const 0))
      (then
        (global.set $inferred (call $tree (i64.const 0) (i64.const 0) (i64.const 0)))
        (return (local.get $raw))))
    (if
      (i64.eq (local.get $tag) (i64.const 1))
      (then
        (global.set $inferred
          (call $lift
            (i64.load
              (call $address
                (i64.sub
                  (i64.sub (i64.add (global.get $context) (local.get $depth)) (local.get $a))
                  (i64.const 1))))
            (i64.const 0)
            (i64.add (local.get $a) (i64.const 1))))
        (return (local.get $raw))))
    (if
      (if (result i32)
        (i64.eq (local.get $tag) (i64.const 4))
        (then (i32.const 1))
        (else (i64.eq (local.get $tag) (i64.const 3))))
      (then
        (local.set $domain (call $asType (local.get $a) (local.get $depth)))
        (local.set $domainRank (global.get $kindRank))
        (call $bind (local.get $depth) (local.get $a))
        (if
          (i64.eq (local.get $tag) (i64.const 3))
          (then
            (local.set $body (call $infer (local.get $b) (i64.add (local.get $depth) (i64.const 1))))
            (local.set $annotation (global.get $inferred))
            (global.set $inferred (call $tree (i64.const 4) (local.get $a) (local.get $annotation)))
            (return
              (call $proof
                (i64.const 3)
                (local.get $domain)
                (local.get $annotation)
                (local.get $body)
                (i64.const 0)))))
        (local.set $body (call $asType (local.get $b) (i64.add (local.get $depth) (i64.const 1))))
        (local.set $rank (global.get $kindRank))
        (if (i64.ge_u (local.get $domainRank) (local.get $rank))
          (then (local.set $rank (i64.add (local.get $domainRank) (i64.const 1)))))
        (global.set $inferred (call $tree (i64.const 0) (local.get $rank) (i64.const 0)))
        (return
          (call $proof
            (i64.const 4)
            (local.get $domain)
            (local.get $body)
            (i64.const 0)
            (i64.const 0)))))
    (local.set $function (call $infer (local.get $a) (local.get $depth)))
    (local.set $product (global.get $inferred))
    (if
      (i64.ne (i64.load (call $address (local.get $product))) (i64.const 4))
      (then
        (local.set $old (local.get $product))
        (drop (call $journey (local.get $old)))
        (local.set $product (global.get $arrival))
        (if (i64.ne (i64.load (call $address (local.get $product))) (i64.const 4)) (then unreachable))
        (local.set $function
          (call $convert
            (local.get $function)
            (local.get $old)
            (local.get $product)
            (local.get $depth)))))
    (local.set $domain (call $first (local.get $product)))
    (local.set $body (call $second (local.get $product)))
    (local.set $argument (call $infer (local.get $b) (local.get $depth)))
    (local.set $checked
      (call $convert
        (local.get $argument)
        (global.get $inferred)
        (local.get $domain)
        (local.get $depth)))
    (global.set $inferred (call $substitute (local.get $body) (local.get $b) (i64.const 0)))
    (return
      (call $proof
        (i64.const 2)
        (local.get $domain)
        (local.get $body)
        (local.get $function)
        (local.get $checked)))
    unreachable)
  (global $out (mut i64) (i64.const 0))
  (func $space (param $width i64) (result i32) (local $p i64)
    (local.set $p (global.get $out))
    (global.set $out (i64.add (local.get $p) (local.get $width)))
    (call $ensure (i64.shr_u (i64.add (global.get $out) (i64.const 7)) (i64.const 3)))
    (i32.wrap_i64 (local.get $p)))
  (func $writeField (param $value i64) (param $width i64) (local $p i32)
    (local.set $p (i32.add (call $space (local.get $width)) (i32.wrap_i64 (local.get $width))))
    (loop $digits
      (local.set $p (i32.sub (local.get $p) (i32.const 1)))
      (i64.store8 (local.get $p) (local.get $value))
      (local.set $value (i64.shr_u (local.get $value) (i64.const 8)))
      (local.set $width (i64.sub (local.get $width) (i64.const 1)))
      (br_if $digits (i64.ne (local.get $width) (i64.const 0))))
    (if (i64.ne (local.get $value) (i64.const 0)) (then unreachable)))
  (func $writeNat (param $value i64)
    (if (i64.lt_s (local.get $value) (i64.const 0)) (then unreachable))
    (if (i64.le_u (local.get $value) (i64.const 0x7fff))
      (then (call $writeField (local.get $value) (i64.const 2)))
      (else (call $writeField (i64.or (local.get $value) (i64.const 0x8000000000000000)) (i64.const 8)))))
  (func $writeRaw (param $p i64) (local $tag i64)
    (local.set $tag (i64.load (call $address (local.get $p))))
    (i64.store8 (call $space (i64.const 1)) (local.get $tag))
    (if
      (i32.wrap_i64 (call $isBinary (local.get $tag)))
      (then
        (call $writeRaw (call $first (local.get $p)))
        (call $writeRaw (call $second (local.get $p))))
      (else (call $writeNat (call $first (local.get $p))))))
  (func $writePath (param $path i64) (local $remaining i64) (local $cell i64)
    (local.set $remaining (i64.load (call $address (local.get $path))))
    (local.set $cell (call $first (local.get $path)))
    (call $writeNat (local.get $remaining))
    (call $writeRaw (i64.load (call $address (local.get $cell))))
    (block $done
      (loop $again
        (br_if $done (i64.le_s (local.get $remaining) (i64.const 0)))
        (call $writeNat (call $first (local.get $cell)))
        (local.set $cell (call $second (local.get $cell)))
        (call $writeRaw (i64.load (call $address (local.get $cell))))
        (local.set $remaining (i64.sub (local.get $remaining) (i64.const 1)))
        (br $again))))
  (func $writeProof (param $p i64) (local $tag i64)
    (local.set $tag (i64.load (call $address (local.get $p))))
    (if (i32.or (i64.le_u (local.get $tag) (i64.const 1)) (i64.eq (local.get $tag) (i64.const 5)))
      (then (call $writeRaw (local.get $p)) (return)))
    (i64.store8 (call $space (i64.const 1)) (local.get $tag))
    (if (i64.eq (local.get $tag) (i64.const 7)) (then
      (call $writeNat (call $first (local.get $p)))
      (call $writeProof (call $second (local.get $p)))
      (return)))
    (if
      (i64.eq (local.get $tag) (i64.const 4))
      (then
        (call $writeProof (call $first (local.get $p)))
        (call $writeProof (call $second (local.get $p))))
      (else
        (if
          (i64.eq (local.get $tag) (i64.const 3))
          (then
            (call $writeProof (call $first (local.get $p)))
            (call $writeRaw (call $second (local.get $p)))
            (call $writeProof (i64.load offset=24 (call $address (local.get $p)))))
          (else
            (if
              (i64.eq (local.get $tag) (i64.const 2))
              (then
                (call $writeRaw (call $first (local.get $p)))
                (call $writeRaw (call $second (local.get $p)))
                (call $writeProof (i64.load offset=24 (call $address (local.get $p))))
                (call $writeProof (i64.load (call $address (i64.add (local.get $p) (i64.const 4))))))
              (else
                (call $writePath (call $first (local.get $p)))
                (call $writePath (call $second (local.get $p)))
                (call $writeProof (i64.load offset=24 (call $address (local.get $p))))
                (call $writeProof (i64.load (call $address (i64.add (local.get $p) (i64.const 4))))))))))))
  (data $titleLine "Explicit PTSrk Proof Certificate v5\0a")
  (func $elaborate (param $bytes i64) (result i64) (local $subject i64) (local $statement i64)
    (local $body i64) (local $checked i64)
    (global.set $resource (i32.const 0))
    (if
      (i32.eqz
        (if (result i32)
          (i64.gt_s (local.get $bytes) (i64.const 0))
          (then (i64.le_s (local.get $bytes) (i64.shl (call $arenaWords) (i64.const 3))))
          (else (i32.const 0))))
      (then unreachable))
    (global.set $cursor (i64.const 0))
    (global.set $limit (local.get $bytes))
    (global.set $free (i64.div_s (i64.add (local.get $bytes) (i64.const 7)) (i64.const 8)))
    (local.set $subject (call $native (i64.const 0)))
    (local.set $statement (call $native (i64.const 0)))
    (if (i64.ne (global.get $cursor) (global.get $limit)) (then unreachable))
    (global.set $room (i64.const 16))
    (global.set $context (call $reserve (global.get $room)))
    (drop (call $asType (local.get $statement) (i64.const 0)))
    (local.set $body (call $infer (local.get $subject) (i64.const 0)))
    (local.set $checked
      (call $convert (local.get $body) (global.get $inferred) (local.get $statement) (i64.const 0)))
    (global.set $outputStart (global.get $free))
    (global.set $out (i64.mul (global.get $outputStart) (i64.const 8)))
    (memory.init $titleLine (call $space (i64.const 36)) (i32.const 0) (i32.const 36))
    (call $writeNat (i64.const 1))
    (call $writeRaw (local.get $statement))
    (call $writeProof (local.get $checked))
    (return (i64.mul (global.get $outputStart) (i64.const 8))) unreachable)
  (func (export "elaborate") (param $n i32) (result i32) (i32.wrap_i64 (call $elaborate (i64.extend_i32_s (local.get $n)))))
  (func $outputSize (result i64)
    (i64.sub (global.get $out) (i64.mul (global.get $outputStart) (i64.const 8))))
  (func (export "outputSize") (result i32) (i32.wrap_i64 (call $outputSize))))
