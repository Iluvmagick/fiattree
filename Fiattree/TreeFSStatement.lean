set_option autoImplicit false

universe u v w

namespace TreeFS

/--
An abstract interface for the tree-shaped transcript compressor.

`State` is the transcript state stored at leaves and internal nodes.
`leaf v` is the state obtained by copying the common base transcript and
absorbing the leaf value `v`.
`absorbLink lvl c right` is the state obtained by absorbing the link
challenge `c` into the right child at tree level `lvl`.

Keeping `leaf` and `absorbLink` separate makes the intended domain
separation explicit in the statement.
-/
structure TranscriptScheme (Value : Type u) (State : Type v) (Challenge : Type w) where
  leaf       : Value → State
  squeeze    : State → Challenge
  absorbLink : Nat → Challenge → State → State

variable {Value : Type u} {State : Type v} {Challenge : Type w}

/-- The asymmetric merge used at one internal node. -/
def mergeNode (T : TranscriptScheme Value State Challenge)
    (lvl : Nat) (left right : State) : State :=
  T.absorbLink lvl (T.squeeze left) right

/-- One reduction round of the active frontier. -/
def pairRound (T : TranscriptScheme Value State Challenge)
    (lvl : Nat) : List State → List State
  | [] => []
  | [s] => [s]
  | left :: right :: rest =>
      mergeNode T lvl left right :: pairRound T lvl rest

/--
`rootStateAux fuel lvl active` performs the binary reduction for at most `fuel`
rounds, starting at level `lvl`.

The intended call site is `fuel = active.length`, which is enough because each
nontrivial round strictly decreases the frontier length.
-/
def rootStateAux (T : TranscriptScheme Value State Challenge)
    (fuel lvl : Nat) (active : List State) : Option State :=
  match fuel with
  | 0 =>
      match active with
      | [] => none
      | [s] => some s
      | _ => none
  | fuel + 1 =>
      match active with
      | [] => none
      | [s] => some s
      | _ => rootStateAux T fuel (lvl + 1) (pairRound T lvl active)

/-- The root transcript state induced by the tree reduction. -/
def rootState (T : TranscriptScheme Value State Challenge)
    (xs : List Value) : Option State :=
  rootStateAux T xs.length 0 (List.map T.leaf xs)

/-- The final challenge squeezed from the root state. -/
def finalChallenge (T : TranscriptScheme Value State Challenge)
    (xs : List Value) : Option Challenge :=
  match rootState T xs with
  | none => none
  | some s => some (T.squeeze s)

/-- Ordinary extensional collision predicate, used as a symbolic stand-in for
computational collision resistance. -/
def Collision {α : Type u} {β : Type v} (f : α → β) : Prop :=
  ∃ x y, x ≠ y ∧ f x = f y

/-- A collision at one level-specific merge node. -/
def NodeCollision (T : TranscriptScheme Value State Challenge) (lvl : Nat) : Prop :=
  Collision (fun p : State × State => mergeNode T lvl p.1 p.2)

/--
Perfect binding for the root transcript state.

The equality-of-length side condition reflects the fact that the note does not
absorb the input length as explicit metadata.  If one wants a variable-length
statement, the natural fix is to absorb a length tag (or equivalent framing)
into the base transcript.
-/
def PerfectBinding (T : TranscriptScheme Value State Challenge) : Prop :=
  ∀ ⦃xs ys : List Value⦄,
    xs.length = ys.length →
    rootState T xs = rootState T ys →
    xs = ys

/-- Roots that can arise from some input list. -/
def ReachableRoot (T : TranscriptScheme Value State Challenge) (s : State) : Prop :=
  ∃ xs, rootState T xs = some s

/--
If one exposes only the squeezed challenge, one additionally needs `squeeze` to
separate reachable roots.
-/
def SqueezeSeparatesRoots (T : TranscriptScheme Value State Challenge) : Prop :=
  ∀ ⦃s₁ s₂ : State⦄,
    ReachableRoot T s₁ →
    ReachableRoot T s₂ →
    T.squeeze s₁ = T.squeeze s₂ →
    s₁ = s₂

/-- Perfect binding for the final squeezed challenge. -/
def PerfectFinalChallengeBinding
    (T : TranscriptScheme Value State Challenge) : Prop :=
  ∀ ⦃xs ys : List Value⦄,
    xs.length = ys.length →
    finalChallenge T xs = finalChallenge T ys →
    xs = ys

/--
Main reduction target for the note:

an equal-length collision at the tree root must already induce either
* a collision in the leaf encoder, or
* a collision in some level-specific merge compressor.

This is the cleanest formal statement of the "Merkle-like binding" intuition.
It is separated from the proof so the signature can evolve independently.
-/
abbrev TreeCollisionReducesToPrimitiveCollision
    (T : TranscriptScheme Value State Challenge)
    {xs ys : List Value}
    (hlen : xs.length = ys.length)
    (hxy  : xs ≠ ys)
    (hroot : rootState T xs = rootState T ys) :
    Prop :=
  let _ := hlen
  let _ := hxy
  let _ := hroot
  Collision T.leaf ∨ ∃ lvl, NodeCollision T lvl

/--
Corollary: if the leaf encoder and every level-specific merge compressor are
collision-free, then the tree transcript is perfectly binding on ordered inputs
of public length.
-/
abbrev PerfectBindingOfCollisionFreePrimitives
    (T : TranscriptScheme Value State Challenge)
    (hleaf  : ¬ Collision T.leaf)
    (hmerge : ∀ lvl, ¬ NodeCollision T lvl) :
    Prop :=
  let _ := hleaf
  let _ := hmerge
  PerfectBinding T

/--
If only the final squeezed challenge is exposed, one needs an extra hypothesis
saying that `squeeze` itself separates reachable roots.

This is strictly stronger than `PerfectBinding` of the root state, and it makes
explicit that "binding of the returned transcript state" and "binding of the
next squeezed challenge" are different statements.
-/
abbrev PerfectFinalChallengeBindingOfRootSeparation
    (T : TranscriptScheme Value State Challenge)
    (hbind : PerfectBinding T)
    (hsq   : SqueezeSeparatesRoots T) :
    Prop :=
  let _ := hbind
  let _ := hsq
  PerfectFinalChallengeBinding T

end TreeFS
