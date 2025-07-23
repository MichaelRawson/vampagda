(declare-sort Examples.Group.X 0)

(declare-fun Examples.Group.mul (Examples.Group.X Examples.Group.X) Examples.Group.X)
(declare-fun Examples.Group.eps () Examples.Group.X)
(assert (! (forall ((x Examples.Group.X)) (forall ((y Examples.Group.X)) (forall ((z Examples.Group.X)) (= (Examples.Group.mul x (Examples.Group.mul y z)) (Examples.Group.mul (Examples.Group.mul x y) z))))) :named Examples.Group.assoc))
(assert (! (forall ((x Examples.Group.X)) (= (Examples.Group.mul (Examples.Group.eps ) x) x)) :named Examples.Group.idl))
(assert (! (forall ((x Examples.Group.X)) (= (Examples.Group.mul x x) (Examples.Group.eps ))) :named Examples.Group.sq))

(declare-const x Examples.Group.X)
(declare-const y Examples.Group.X)
(assert-not (! (= (Examples.Group.mul x y) (Examples.Group.mul y x)) :named Examples.Group.comm))

