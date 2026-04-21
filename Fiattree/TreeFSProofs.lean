import Fiattree.TreeFSStatement

set_option autoImplicit false

universe u v w

namespace TreeFS

variable {Value : Type u} {State : Type v} {Challenge : Type w}

theorem treeCollision_reduces_to_primitiveCollision
    (T : TranscriptScheme Value State Challenge)
    {xs ys : List Value}
    (hlen : xs.length = ys.length)
    (hxy  : xs ≠ ys)
    (hroot : rootState T xs = rootState T ys) :
    TreeCollisionReducesToPrimitiveCollision
      (T := T) (xs := xs) (ys := ys) hlen hxy hroot := by
  sorry

theorem perfectBinding_of_collisionFreePrimitives
    (T : TranscriptScheme Value State Challenge)
    (hleaf  : ¬ Collision T.leaf)
    (hmerge : ∀ lvl, ¬ NodeCollision T lvl) :
    PerfectBindingOfCollisionFreePrimitives T hleaf hmerge := by
  sorry

theorem perfectFinalChallengeBinding_of_rootSeparation
    (T : TranscriptScheme Value State Challenge)
    (hbind : PerfectBinding T)
    (hsq   : SqueezeSeparatesRoots T) :
    PerfectFinalChallengeBindingOfRootSeparation T hbind hsq := by
  sorry

end TreeFS
