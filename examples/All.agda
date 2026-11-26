{-# OPTIONS --allow-exec #-}
-- The examples that are expected to check, but Complex (which runs the
-- provers for about 20 s; ComplexKept is its proofs, kept) and Pretty
-- (whose --rewriting importing modules would need too): agda All.agda
-- checks them all.  Agda does not check a module again if its interface
-- is up to date, so the macros of an example run only when it, Vampire or
-- Problem changed; tools/test.sh checks each from scratch, and also
-- Printed, which fails on purpose.
module All where

import Clauses
import Combinators
import ComplexKept
import CustomConfig
import Datatypes
import Example
import Harder
import Kept
import Manual
import Predicates
import Softmax
