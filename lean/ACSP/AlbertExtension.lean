import ACSP.AlbertSelection
import ACSP.AlbertPlanes

/-! # Carrying the rational matrix identity to the auxiliary place -/
namespace ACSP.Cayley.Double
open Matrix Hermitian Topology Detection
open scoped Matrix commutatorElement
noncomputable section

variable {F V D : Type} [Field F] [NonAssocRing V] [Module F V] [StarRing V]
    [Ring D] [StarRing D] [Algebra F D] (C : Coordinates F D V)
    {d : Fˣ}
local notation "H" => gram (D := D) (d : F)

theorem right_axis (a : isometries H) (i j : Fin 3) :
    C.join (a * axis d).val.val 0 i j =
      if j = 0 then C.incl (a.val.val i j) else -C.incl (a.val.val i j) := by
  change C.incl ((a.val.val * symm (first D)) i j) = _
  fin_cases j <;> simp [symm,Matrix.mul_apply,
    first,Fin.sum_univ_three,Matrix.one_apply]

variable {K O R : Type} [Field K] [NonAssocRing O] [Module K O] [StarRing O]
    [Ring R] [StarRing R] [Algebra K R] (W : Coordinates K R O)
    {M : Composition F V} {N : Composition K O} {σ : F →+* K} (e : Composition.Extension M N σ)
    {b : Kˣ}

theorem extend_axis {p : Mat V} {w : Mat O} (a : isometries H)
    (z : isometries (gram (D := R) (b:K)))
    (entries : ∀ i j, W.incl (z.val.val i j) = e.ι (C.incl (a.val.val i j)))
    (ext : ∀ i j, w i j = e.ι (p i j))
    (eq : C.join (a * axis d).val.val 0 = p + p - 1) :
    W.join (z * axis b).val.val 0 = w + w - 1 := by
  ext i j
  have h := congrArg e.ι (congrFun (congrFun eq i) j)
  have one : e.ι ((1 : Mat V) i j) = (1 : Mat O) i j := by
    by_cases he : i = j <;> simp [Matrix.one_apply,he,e.one]
  rw [right_axis,Matrix.sub_apply,Matrix.add_apply,map_sub,map_add,one] at h
  rw [right_axis,entries,Matrix.sub_apply,Matrix.add_apply,ext,← h]
  split <;> simp

theorem choose_index {A Γ I : Type} [TopologicalSpace A] [One A] {ρ : Γ → A}
    (dense : DenseRange ρ) {U : Set A} (op : IsOpen U) (acc : (1 : A) ∈ closure U)
    {good : Γ → I → Prop} (pts : ∀ g, ρ g ∈ U → ∃ i, good g i) : Nonempty I := by
  have nu : U.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,closure_empty] at acc
    exact acc
  obtain ⟨g,hg⟩ := dense.exists_mem_open op nu
  obtain ⟨i,_⟩ := pts g hg
  exact ⟨i⟩

end
end ACSP.Cayley.Double
