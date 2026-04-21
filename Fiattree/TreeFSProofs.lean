import Mathlib
import Fiattree.TreeFSStatement

set_option autoImplicit false

universe u v w

namespace TreeFS

variable {Value : Type u} {State : Type v} {Challenge : Type w}

theorem collisionFree_injective {α : Type u} {β : Type v} {f : α → β}
    (hfree : ¬ Collision f) : Function.Injective f := by
  intro x y hxy
  by_contra hne
  exact hfree ⟨x, y, hne, hxy⟩

theorem pairRound_length_le (T : TranscriptScheme Value State Challenge)
    (lvl : Nat) : ∀ xs : List State, (pairRound T lvl xs).length ≤ xs.length
  | [] => by simp [pairRound]
  | [a] => by simp [pairRound]
  | a :: b :: rest => by
      have ih := pairRound_length_le T lvl rest
      have : Nat.succ (pairRound T lvl rest).length ≤ Nat.succ (Nat.succ rest.length) := by
        exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_succ _))
      simpa [pairRound]

theorem pairRound_length_lt_of_two_le (T : TranscriptScheme Value State Challenge)
    (lvl : Nat) : ∀ {xs : List State}, 2 ≤ xs.length → (pairRound T lvl xs).length < xs.length
  | [], h => by cases h
  | [a], h => by simp at h
  | a :: b :: rest, _ => by
      have hle : (pairRound T lvl rest).length ≤ rest.length := pairRound_length_le T lvl rest
      simp [pairRound]
      omega

theorem pairRound_length_eq_of_length_eq (T : TranscriptScheme Value State Challenge)
    (lvl : Nat) :
    ∀ {xs ys : List State},
      xs.length = ys.length →
      (pairRound T lvl xs).length = (pairRound T lvl ys).length
  | [], [], _ => by simp [pairRound]
  | [], _ :: _, h => by simp at h
  | [a], [], h => by simp at h
  | [a], [b], _ => by simp [pairRound]
  | [a], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h
  | _ :: _ :: _, [c], h => by simp at h
  | a :: b :: xs, c :: d :: ys, h => by
      have htail : xs.length = ys.length := by
        simpa using Nat.succ.inj (Nat.succ.inj h)
      simpa [pairRound] using congrArg Nat.succ (pairRound_length_eq_of_length_eq T lvl htail)

theorem pairRound_injective_of_length_eq (T : TranscriptScheme Value State Challenge)
    (lvl : Nat)
    (hinj : Function.Injective (fun p : State × State => mergeNode T lvl p.1 p.2)) :
    ∀ {xs ys : List State},
      xs.length = ys.length →
      pairRound T lvl xs = pairRound T lvl ys →
      xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | [a], [], hlen, _ => by simp at hlen
  | [a], [b], _, hEq => by simpa [pairRound] using hEq
  | [a], _ :: _ :: _, hlen, _ => by simp at hlen
  | _ :: _ :: _, [], hlen, _ => by simp at hlen
  | _ :: _ :: _, [c], hlen, _ => by simp at hlen
  | a :: b :: xs, c :: d :: ys, hlen, hEq => by
      have hcons :
          mergeNode T lvl a b :: pairRound T lvl xs =
            mergeNode T lvl c d :: pairRound T lvl ys := by
        simpa [pairRound] using hEq
      have hhead : mergeNode T lvl a b = mergeNode T lvl c d :=
        (List.cons.inj hcons).1
      have htailEq : pairRound T lvl xs = pairRound T lvl ys :=
        (List.cons.inj hcons).2
      have hpair : (a, b) = (c, d) := hinj hhead
      have htailLen : xs.length = ys.length := by
        simpa using Nat.succ.inj (Nat.succ.inj hlen)
      have hrest : xs = ys :=
        pairRound_injective_of_length_eq T lvl hinj htailLen htailEq
      have hc : c = a := by simpa using congrArg Prod.fst hpair.symm
      have hd : d = b := by simpa using congrArg Prod.snd hpair.symm
      subst c
      subst d
      simp [hrest]

theorem rootStateAux_exists_of_pos (T : TranscriptScheme Value State Challenge) :
    ∀ {fuel lvl} {active : List State},
      0 < active.length →
      active.length ≤ fuel →
      ∃ s, rootStateAux T fuel lvl active = some s
  | 0, _, _, hpos, hle => by
      have : False := by omega
      exact False.elim this
  | fuel + 1, lvl, [], hpos, _ => by cases hpos
  | fuel + 1, _, [a], _, _ => by
      exact ⟨a, by simp [rootStateAux]⟩
  | fuel + 1, lvl, a :: b :: rest, _, hle => by
      have hpairPos : 0 < (pairRound T lvl (a :: b :: rest)).length := by
        simp [pairRound]
      have hpairLe : (pairRound T lvl (a :: b :: rest)).length ≤ fuel := by
        have hlt : (pairRound T lvl (a :: b :: rest)).length < (a :: b :: rest).length :=
          pairRound_length_lt_of_two_le T lvl (by simp)
        omega
      simpa [rootStateAux] using
        (rootStateAux_exists_of_pos (T := T) (fuel := fuel) (lvl := lvl + 1)
          (active := pairRound T lvl (a :: b :: rest)) hpairPos hpairLe)

theorem rootStateAux_injective_of_length_le (T : TranscriptScheme Value State Challenge)
    (hmerge : ∀ lvl, ¬ NodeCollision T lvl) :
    ∀ {fuel lvl} {xs ys : List State},
      xs.length = ys.length →
      xs.length ≤ fuel →
      rootStateAux T fuel lvl xs = rootStateAux T fuel lvl ys →
      xs = ys
  | 0, _, xs, ys, hlen, hle, _ => by
      have hx0 : xs.length = 0 := by omega
      have hy0 : ys.length = 0 := by omega
      have hxs : xs = [] := by
        cases xs with
        | nil => rfl
        | cons x xs => simp at hx0
      have hys : ys = [] := by
        cases ys with
        | nil => rfl
        | cons y ys => simp at hy0
      simp [hxs, hys]
  | fuel + 1, _, [], [], _, _, _ => rfl
  | fuel + 1, _, [], _ :: _, hlen, _, _ => by simp at hlen
  | fuel + 1, _, [a], [], hlen, _, _ => by simp at hlen
  | fuel + 1, _, [a], [b], _, _, hEq => by
      have hab : a = b := by simpa [rootStateAux] using hEq
      simp [hab]
  | fuel + 1, _, [a], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | fuel + 1, _, _ :: _ :: _, [], hlen, _, _ => by simp at hlen
  | fuel + 1, _, _ :: _ :: _, [c], hlen, _, _ => by simp at hlen
  | fuel + 1, lvl, a :: b :: xs, c :: d :: ys, hlen, hle, hEq => by
      have hrec :
          rootStateAux T fuel (lvl + 1) (pairRound T lvl (a :: b :: xs)) =
            rootStateAux T fuel (lvl + 1) (pairRound T lvl (c :: d :: ys)) := by
        simpa [rootStateAux] using hEq
      have hpairLen :
          (pairRound T lvl (a :: b :: xs)).length =
            (pairRound T lvl (c :: d :: ys)).length :=
        pairRound_length_eq_of_length_eq T lvl hlen
      have hpairLe : (pairRound T lvl (a :: b :: xs)).length ≤ fuel := by
        have hlt : (pairRound T lvl (a :: b :: xs)).length < (a :: b :: xs).length :=
          pairRound_length_lt_of_two_le T lvl (by simp)
        omega
      have hpairEq :
          pairRound T lvl (a :: b :: xs) = pairRound T lvl (c :: d :: ys) :=
        rootStateAux_injective_of_length_le T hmerge hpairLen hpairLe hrec
      exact pairRound_injective_of_length_eq T lvl (collisionFree_injective (hmerge lvl))
        hlen hpairEq

theorem rootState_exists_of_ne_nil (T : TranscriptScheme Value State Challenge) :
    ∀ {xs : List Value}, xs ≠ [] → ∃ s, rootState T xs = some s
  | [], h => by cases h rfl
  | x :: xs, _ => by
      simpa [rootState] using
        (rootStateAux_exists_of_pos (T := T) (fuel := (x :: xs).length) (lvl := 0)
          (active := List.map T.leaf (x :: xs)) (by simp) (by simp))

theorem perfectBinding_of_collisionFreePrimitives
    (T : TranscriptScheme Value State Challenge)
    (hleaf : ¬ Collision T.leaf)
    (hmerge : ∀ lvl, ¬ NodeCollision T lvl) :
    PerfectBindingOfCollisionFreePrimitives T hleaf hmerge := by
  intro xs ys hlen hroot
  have hmapEq :
      List.map T.leaf xs = List.map T.leaf ys := by
    apply rootStateAux_injective_of_length_le (T := T) (hmerge := hmerge)
      (fuel := xs.length) (lvl := 0) (xs := List.map T.leaf xs) (ys := List.map T.leaf ys)
    · simpa using hlen
    · simp
    · simpa [rootState, hlen] using hroot
  exact (List.map_injective_iff.2 (collisionFree_injective hleaf)) hmapEq

theorem treeCollision_reduces_to_primitiveCollision
    (T : TranscriptScheme Value State Challenge)
    {xs ys : List Value}
    (hlen : xs.length = ys.length)
    (hxy : xs ≠ ys)
    (hroot : rootState T xs = rootState T ys) :
    TreeCollisionReducesToPrimitiveCollision
      (T := T) (xs := xs) (ys := ys) hlen hxy hroot := by
  by_contra hcontra
  have hleaf : ¬ Collision T.leaf := by
    intro h
    exact hcontra (Or.inl h)
  have hmerge : ∀ lvl, ¬ NodeCollision T lvl := by
    intro lvl h
    exact hcontra (Or.inr ⟨lvl, h⟩)
  exact hxy ((perfectBinding_of_collisionFreePrimitives T hleaf hmerge) hlen hroot)

theorem perfectFinalChallengeBinding_of_rootSeparation
    (T : TranscriptScheme Value State Challenge)
    (hbind : PerfectBinding T)
    (hsq : SqueezeSeparatesRoots T) :
    PerfectFinalChallengeBindingOfRootSeparation T hbind hsq := by
  intro xs ys hlen hfinal
  cases xs with
  | nil =>
      have hy0 : ys.length = 0 := by simpa using hlen.symm
      have hys : ys = [] := by
        cases ys with
        | nil => rfl
        | cons y ys => simp at hy0
      simp [hys]
  | cons x xs' =>
      cases ys with
      | nil => simp at hlen
      | cons y ys' =>
          obtain ⟨sx, hsx⟩ := rootState_exists_of_ne_nil (T := T) (xs := x :: xs') (by simp)
          obtain ⟨sy, hsy⟩ := rootState_exists_of_ne_nil (T := T) (xs := y :: ys') (by simp)
          have hsqueeze : T.squeeze sx = T.squeeze sy := by
            simpa [finalChallenge, hsx, hsy] using hfinal
          have hs : sx = sy := hsq ⟨x :: xs', hsx⟩ ⟨y :: ys', hsy⟩ hsqueeze
          have hroot : rootState T (x :: xs') = rootState T (y :: ys') := by
            simp [hsx, hsy, hs]
          exact hbind hlen hroot

end TreeFS
