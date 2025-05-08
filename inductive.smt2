; inductive definition of natural numbers
(declare-datatype nat ((zero) (s (p nat))))

; plus is a free function defined by cases
(declare-fun plus (nat nat) nat)
(assert (forall ((x nat)) (= (plus zero x) x)))
(assert (forall ((x nat) (y nat)) (= (plus (s x) y) (s (plus x y)))))

; goal
(assert-not (forall ((x nat) (y nat)) (= (plus x (s y)) (s (plus x y)))))
