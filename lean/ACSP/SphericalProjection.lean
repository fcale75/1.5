import ACSP.PrincipalShift
import ACSP.FiniteFourier

/-!
# A nonzero nilpotent character at every positive odd depth

The vector may itself be a linear map. This gives the same finite
linear combination of translations for all vectors in a simple space.
-/
namespace ACSP.Sp.Line
open Matrix Residue
noncomputable section
variable {P F k V : Type} [Field P] [Field F] [Fintype F] [Field k]
    [AddCommGroup V] [Module k V] {O : Subring P}

theorem odd_projection (π : Pˣ) (hp : π.val ∈ O)
    (red : O →+* F) (onto : Function.Surjective red)
    (ker : ∀ x : O, red x = 0 → π.inv*x.val ∈ O)
    (ψ : F → kˣ) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (nt : ∃ x, ψ x ≠ 1) (card : (Fintype.card F : k) ≠ 0)
    (ρ : SL P →* V ≃ₗ[k] V) {v : V}
    (fixed : ∀ g ∈ integralMatrices O, ρ g v = v)
    (moved : ∃ x ∈ O, ρ (n (π.inv*x)) v ≠ v) (m : ℕ) :
    ∃ a : F, a ≠ 0 ∧ ∃ w ∈ Submodule.span k (Set.range fun g => ρ g v), w ≠ 0 ∧
      ∀ (X : Matrix (Fin 2) (Fin 2) O) (g : SL P),
        g.val = 1 + π.val^(2*m+1) • X.map O.subtype →
        ρ g w = (ψ (a*red (X 0 1)) : k) • w := by
  classical
  let t := π^m
  have ht : t.val ∈ O := by
    change ((π^m:Pˣ) : P) ∈ O
    rw [Units.val_pow_eq_pow_val]
    exact O.pow_mem hp _
  choose s hs using onto
  let u := fun x => ρ (shearCoset π t (s x)) v
  have same (x : O) : u (red x) = ρ (shearCoset π t x) v :=
    same_residue π t red ker fixed (hs _)
  obtain ⟨x,hx,mv⟩ := moved
  have ne : u (red ⟨x,hx⟩) ≠ u (red 0) := by
    rw [same,same,shearCoset,shearCoset,map_mul,map_mul,LinearEquiv.mul_apply,
      LinearEquiv.mul_apply]
    apply (ρ _).injective.ne
    have one : n (π.inv*(0:O).val) = 1 := by
      apply Subtype.ext
      change (n (π.inv*0)).val = (1 : Matrix (Fin 2) (Fin 2) P)
      simp [n,one_fin_two]
    rw [one,map_one]
    exact mv
  obtain ⟨a,na,nz⟩ := Residue.nonzero ψ add nt card u ne
  refine ⟨a,na,fourier ψ u a,?_,nz,?_⟩
  · apply Submodule.sum_mem
    intro y _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨shearCoset π t (s y),rfl⟩)
  · intro X g level
    have e : π.val^(2*m+1) = π.val * t.val^2 := by
      unfold t
      rw [pow_succ',Units.val_pow_eq_pow_val,← pow_mul,mul_comm 2 m]
    rw [e] at level
    have act (y : F) : ρ g (u y) = u (y+red (X 0 1)) := by
      obtain ⟨h,mem,eq⟩ := shift_coset π t hp ht X (s y) g level
      have r := same (s y+X 0 1)
      rw [map_add,hs] at r
      change ρ g (ρ (shearCoset π t (s y)) v) = _
      rw [← LinearEquiv.mul_apply,← map_mul,eq,map_mul,LinearEquiv.mul_apply,
        fixed _ mem,r]
    rw [← Residue.shift ψ add u a (red (X 0 1))]
    simp only [fourier,map_sum,map_smul,act]

end
end ACSP.Sp.Line
