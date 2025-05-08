(declare-sort elt 0)

; identity element
(declare-const identity elt)
; group operator
(declare-fun multiply (elt elt) elt)

; x(yz) = (xy)z
(assert (forall ((x elt) (y elt) (z elt)) (= (multiply x (multiply y z)) (multiply (multiply x y) z))))
; ex = x
(assert (forall ((x elt)) (= (multiply identity x) x)))

; xx = e
(assert (forall ((x elt)) (= (multiply x x) identity)))

; therefore: the group operator is commutative
(assert-not (forall ((x elt) (y elt)) (= (multiply x y) (multiply y x))))
