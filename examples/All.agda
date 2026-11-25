{-# OPTIONS --allow-exec #-}
-- The examples that are expected to check, and Problem with its golden
-- tests, but Complex (which runs the provers for about 20 s; ComplexKept
-- is its proofs, kept) and Pretty (whose --rewriting importing modules
-- would need too): agda All.agda checks them all.  Agda does not check a module
-- again if its interface is up to date, so the macros of an example run
-- only when it, Vampire or Problem changed; tools/test.sh checks each from
-- scratch, and also the examples that fail on purpose (Fail, FailDep,
-- Printed).
module All where

import Problem
import Clauses
import Combinators
import ComplexKept
import CustomConfig
import Datatypes
import Example
import Harder
import Kept
import Manual
import ManualRecord
import Modules
import Phantom
import Predicates
import Softmax
import WithLists
