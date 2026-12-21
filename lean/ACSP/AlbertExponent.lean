import ACSP.AlbertAxisOrbit

/-! # The eighth power of any abelian character of the rational Albert group is trivial -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
variable [Nontrivial O] [FiniteDimensional F O] (M : Composition F O)
    (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : O, x ≠ 0 → 0 < ν (M.norm x))

open Hermitian
open scoped Quaternion
set_option maxHeartbeats 1300000
variable (dim : finrank F O = 8) (norms : PositiveNorms F)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
variable {A : Type} [CommGroup A]
include dim ξ pos norms neg other

theorem axis_move (χ : G →* A) (g : G) : ∃ b : G, χ b ^ 4 = 1 ∧ b.val (e 2) = g.val (e 2) := by
  obtain ⟨x,real,nl,tot,pr⟩ := axis_chart M ξ pos neg other g
  have ani (y) (n : y ≠ 0) : M.norm y ≠ 0 := (map_ne_zero ξ).mp (pos ξ y n).ne'
  obtain ⟨P,pa,pb,mv,mw⟩ := Composition.containing_pair dim ani (x 0) (x 1)
  obtain ⟨C,inc,_⟩ := P.doubling dim (Composition.trace_regular ani) pa pb
  have := division M ξ pos C
  let _ := P.divisionRing
  have hd : P.model.definite := by
    intro ν
    have p (y : O) (n : -M.norm y ≠ 0) : ν (-M.norm y) < 0 := by
      rw [map_neg]
      apply neg_neg_of_pos
      apply pos ν y
      intro hy
      apply n
      rw [hy,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,neg_zero]
    exact ⟨p P.i pa,p P.j pb⟩
  have mem (i : Fin 3) : x i ∈ LinearMap.range C.incl := by
    rw [inc]
    fin_cases i
    · exact mv
    · exact mw
    · exact real.symm ▸ P.scalar_mem (M.re (x 2))
  choose z hz using mem
  obtain ⟨y,ny⟩ := norms.model hd ξ _ (div_ne_zero d.ne_zero nl) tot
  obtain ⟨u,hu⟩ := axis_to_projector (d := d) (S := S) P.model C M x z hz nl y ny
  exact ⟨C.subgroup P.model d S u,
    plane_fourth P.model hd norms (χ.comp (C.subgroup P.model d S)) u,
    Subtype.ext (hu.trans pr)⟩

theorem rational_eighth (χ : G →* A) (g : G) : χ g ^ 8 = 1 := by
  obtain ⟨b,hb,mv⟩ := axis_move M ξ pos dim norms neg other χ g
  have fix : (b⁻¹ * g).val (e 2) = e 2 := by
    change b.val.symm (g.val (e 2)) = e 2
    rw [← mv,b.val.symm_apply_apply]
  have k := exponent_eight M ξ pos dim norms χ (b⁻¹ * g) fix
  have t : χ b ^ 8 = 1 := by rw [show 8 = 4*2 from rfl,pow_mul,hb,one_pow]
  rwa [map_mul,map_inv,mul_pow,inv_pow,t,inv_one,one_mul] at k

end
end ACSP.Cayley.Double.Corner
