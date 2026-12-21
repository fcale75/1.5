import ACSP.FullLayerMatrices
import ACSP.FullPrincipal

/-!
# A character on the full layer and its two diagonal parameters

The additive character in characteristic zero may depend on the
place. Its reduction is precisely the character used to construct
the product. A change of residue basis now gives the two distinct
parameters needed in the principal series argument.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix OddDivision Picard
open scoped Matrix
noncomputable section
variable {A T k K : Type} [Group A] [Group T] [TopologicalSpace T]
    [Field k] [NormedField K] [IsUltrametricDist K]
    {Δ : Subgroup T} {e : T →* A} {Γ U : Subgroup A}
    {v : OddPlace T k Δ} {m : ℕ}

structure FullCharacter (w : Classes Γ U → K) (v : OddPlace T k Δ) (m : ℕ)
    (j : GL (Fin 2) v.P →* A) (σ : order K →+* k) where
  M : Matrix (Fin 2) (Fin 2) v.F
  reg : SplitRegular M
  φ : v.F → Kˣ
  add : ∀ x y, φ (x+y) = φ x * φ y
  nt : ∃ y, φ y ≠ 1
  red : ∀ x, ∃ a : order K, a.val = (φ x : K) ∧ σ a = (v.ψ x : k)
  char : ∀ (h : GL (Fin 2) v.P) X, h.val = entry (v.depth m) X →
    ClassSet.translate K Γ U (j h) w = (φ (M * X.map v.red).trace : K) • w

variable {w : Classes Γ U → K} {σ : order K →+* k} {j : GL (Fin 2) v.P →* A}

theorem PrincipalMatrices.full (D : PrincipalMatrices e U v m)
    (realize : ∀ (h : GL (Fin 2) v.P) X, h.val = entry (v.depth m) X → D.p X = j h)
    (nw : w ≠ 0) {M : Matrix (Fin 2) (Fin 2) v.F} (reg : SplitRegular M)
    (given : ∀ Y g, v.Level m Y g → ∃ a : order K,
      ClassSet.translate K Γ U (e (v.i g)) w = a.val • w ∧
      σ a = (v.ψ (M * Y.map v.red).trace : k)) :
    Nonempty (FullCharacter w v m j σ) := by
  obtain ⟨L,hl⟩ := D.representatives
  obtain ⟨φ,add,nt,red,char⟩ := L.full σ nw reg given
  refine ⟨⟨M,reg,φ,add,nt,red,?_⟩⟩
  intro h X hx
  rw [← realize h X hx,← equal_translate (hl X)]
  exact char _

theorem FullCharacter.diagonal (c : FullCharacter w v m j σ) :
    ∃ (d : Fin 2 → v.F) (V : GL (Fin 2) v.F), Function.Injective d ∧
      ∀ (h : GL (Fin 2) v.P) X Y, h.val = entry (v.depth m) X →
        X.map v.red = V.val * Y * V.inv →
        ClassSet.translate K Γ U (j h) w = (c.φ (Matrix.diagonal d * Y).trace : K) • w := by
  obtain ⟨_,l,_,ne,B,unit,eq⟩ := c.reg
  let V := ((isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr unit)).unit
  let d := ![l,-l]
  have diag : Matrix.diagonal d = !![l,0;0,-l] := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [d]
  have e : c.M * V.val = V.val * Matrix.diagonal d := by unfold V; rw [diag,IsUnit.unit_spec]; exact eq
  refine ⟨d,V,?_,?_⟩
  · intro i a
    fin_cases i <;> fin_cases a <;> simp [d,ne,Ne.symm ne]
  intro h X Y hx hy
  rw [c.char _ _ hx,hy,← Matrix.mul_assoc,← Matrix.mul_assoc,e,
    trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,V.inv_val,Matrix.one_mul]

end
end ACSP.Balls
