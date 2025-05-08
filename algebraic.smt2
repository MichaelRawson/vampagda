(declare-sort nat 0)

(declare-const zero nat)
(declare-fun s (nat) nat)
(declare-fun plus (nat nat) nat)

; zero-plus
(assert (forall ((x nat)) (= (plus zero x) x)))
; succ-plus
(assert (forall ((x nat) (y nat)) (= (plus (s x) y) (s (plus x y)))))
; plus is commutative
(assert (forall ((x nat) (y nat)) (= (plus x y) (plus y x))))

; goal
(assert-not (forall ((x nat) (y nat)) (= (plus x (s y)) (s (plus x y)))))
