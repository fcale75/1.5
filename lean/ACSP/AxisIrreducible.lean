import ACSP.SplitByTraces
import ACSP.SimpleCharacters
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Irreducibility from a diagonal element and an interchange

The projector (A−b)/(a−b) produces one coordinate vector. An
interchange gives the other. The argument works after any extension
of the coefficient field.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
variable {G k : Type} [Group G] [Field k] {ρ : G →* GL (Fin 2) k}

def linear (ρ : G →* GL (Fin 2) k) : Representation k G (Fin 2 → k) where
  toFun g := Matrix.toLin' (ρ g).val
  map_one' := by rw [map_one,Units.val_one,toLin'_one]; rfl
  map_mul' g h := by rw [map_mul,Units.val_mul,toLin'_mul]; rfl

theorem axis_span {w s : G} (diag : fixes ρ w)
    (ne : (ρ w).val 0 0 ≠ (ρ w).val 1 1) (sw : swaps ρ s)
    (L : Submodule k (Fin 2 → k)) (st : ∀ g x, x ∈ L → (ρ g).val *ᵥ x ∈ L)
    (nz : L ≠ ⊥) : L = ⊤ := by
  have det := GeneralLinearGroup.det_ne_zero (ρ s)
  rw [det_fin_two,sw.1,zero_mul,zero_sub,neg_ne_zero] at det
  have up := left_ne_zero_of_mul det
  have down := right_ne_zero_of_mul det
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have first : ∃ y ∈ L, y 0 ≠ 0 := by
    by_cases h : x 0 = 0
    · have h1 : x 1 ≠ 0 := by
        intro e
        exact nx (by funext i; fin_cases i <;> assumption)
      exact ⟨_,st s _ hx,by simpa [mulVec,dotProduct,Fin.sum_univ_two,h] using mul_ne_zero up h1⟩
    exact ⟨x,hx,h⟩
  obtain ⟨y,hy,ny⟩ := first
  have e : ![1,0] ∈ L := by
    let d := ((ρ w).val 0 0 - (ρ w).val 1 1) * y 0
    have nd : d ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ne) ny
    have eq : (ρ w).val *ᵥ y - (ρ w).val 1 1 • y = d • ![1,0] := by
      funext i
      fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,diag.1,diag.2,d,sub_mul]
    have mem := L.sub_mem (st w _ hy) (L.smul_mem ((ρ w).val 1 1) hy)
    rw [eq] at mem
    exact (L.smul_mem_iff nd).mp mem
  have f : ![0,1] ∈ L := by
    have eq : (ρ s).val *ᵥ ![1,0] = (ρ s).val 1 0 • ![0,1] := by
      funext i
      fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,sw.1]
    have mem := st s _ e
    rw [eq] at mem
    exact (L.smul_mem_iff down).mp mem
  apply top_unique
  intro z _
  have eq : z 0 • ![1,0] + z 1 • ![0,1] = z := by
    funext i
    fin_cases i <;> simp
  exact eq ▸ L.add_mem (L.smul_mem _ e) (L.smul_mem _ f)

theorem irreducible_change {B : GL (Fin 2) k} {w s : G}
    (diag : fixes (basisChange ρ B) w)
    (ne : (basisChange ρ B w).val 0 0 ≠ (basisChange ρ B w).val 1 1)
    (sw : swaps (basisChange ρ B) s) : (linear ρ).IsIrreducible := by
  apply SimpleTrace.irreducible
  intro L st nz
  have inj : Function.Injective (Matrix.toLin' B.val) := by
    intro x y h
    have h' := congrArg (fun v => B.inv *ᵥ v) h
    simpa [toLin'_apply,mulVec_mulVec,B.inv_val] using h'
  apply Submodule.map_injective_of_injective inj
  have eq (M : Submodule k (Fin 2 → k))
      (stable : ∀ g x, x ∈ M → (linear ρ) g x ∈ M) (nonzero : M ≠ ⊥) :
      M.map (Matrix.toLin' B.val) = ⊤ := by
    apply axis_span diag ne sw
    · rintro g _ ⟨x,hx,rfl⟩
      refine ⟨_,stable g x hx,?_⟩
      change B.val *ᵥ ((ρ g).val *ᵥ x) = (B * ρ g * B⁻¹).val *ᵥ (B.val *ᵥ x)
      rw [mulVec_mulVec,mulVec_mulVec,← Units.val_mul,← Units.val_mul,inv_mul_cancel_right]
    intro h
    exact nonzero (Submodule.map_injective_of_injective inj (h.trans (Submodule.map_bot _).symm))
  exact (eq L st nz).trans (eq ⊤ (fun _ _ _ => Submodule.mem_top) top_ne_bot).symm

def Absolute (ρ : G →* GL (Fin 2) k) : Prop :=
  ∀ (K : Type) [Field K] (f : k →+* K),
    (linear ((GeneralLinearGroup.map f).comp ρ)).IsIrreducible

theorem absolute_change {B : GL (Fin 2) k} {w s : G}
    (diag : fixes (basisChange ρ B) w)
    (ne : (basisChange ρ B w).val 0 0 ≠ (basisChange ρ B w).val 1 1)
    (sw : swaps (basisChange ρ B) s) : Absolute ρ := by
  intro K _ f
  let p := GeneralLinearGroup.map (n := Fin 2) f
  have entry (g : G) (i j : Fin 2) :
      (basisChange (p.comp ρ) (p B) g).val i j = f ((basisChange ρ B g).val i j) := by
    have eq : basisChange (p.comp ρ) (p B) g = p (basisChange ρ B g) := by
      change p B * p (ρ g) * (p B)⁻¹ = p (B * ρ g * B⁻¹)
      rw [map_mul,map_mul,map_inv]
    rw [eq]
    rfl
  apply irreducible_change (B := p B) (w := w) (s := s)
  · change fixes (basisChange (p.comp ρ) (p B)) w
    simp only [fixes,entry,diag.1,diag.2,map_zero,and_self]
  · exact fun h => ne (f.injective ((entry w 0 0).symm.trans (h.trans (entry w 1 1))))
  · change swaps (basisChange (p.comp ρ) (p B)) s
    simp only [swaps,entry,sw.1,sw.2,map_zero,and_self]

theorem Sign.absolute [TopologicalSpace G] {B : GL (Fin 2) k}
    {ε : G →* Multiplicative (ZMod 2)} (h : Sign (basisChange ρ B) ε)
    {w : G} {a b : kˣ} (reg : a ≠ b)
    (eq : (basisChange ρ B w).val = diagonal ![a.val,b.val]) : Absolute ρ := by
  obtain ⟨z,hz⟩ := exists_ne (1 : Multiplicative (ZMod 2))
  obtain ⟨s,hs⟩ := h.onto z
  refine absolute_change (w := w) ?_ ?_ ((h.anti s).mp (hs.symm ▸ hz))
  · simp [fixes,eq]
  rw [eq,diagonal_apply_eq,diagonal_apply_eq]
  exact fun e => reg (Units.ext e)

end
end ACSP.TwoLines
