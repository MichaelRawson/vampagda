(declare-sort d 0)
(declare-fun mul (d d) d)
(declare-const eps d)

(assert (! (forall ((x d) (y d) (z d)) (= (mul (mul x y) z) (mul x (mul y z)))) :named assoc))
(assert (! (forall ((x d)) (= (mul eps x) x)) :named idl))
(assert (! (forall ((x d)) (= (mul x x) eps)) :named sq))

(declare-const x d)
(declare-const y d)
(assert-not (= (mul x y) (mul y x)))
