import ACSP.UnitarySetup
import ACSP.Perpendicular

/-!
# Detection on the actual perpendicular subgroup

Keep the two auxiliary primes for the point reflection fixed. The
three places in each approximation are the first and second testing
places and the auxiliary place of the contracting torus.
-/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {ρ : (B.hermitian d).group →* G}
    {U : OpenSubgroup G} {ℓ : ℕ} [Fact ℓ.Prime]

open Auxiliary
variable {P : Type} [Field P]

section Abstract
variable {A H C : Type} [Group A] [Group H] [Group C]
    [TopologicalSpace A] [IsTopologicalGroup A] [TotallyDisconnectedSpace A]
    [TopologicalSpace H] [IsTopologicalGroup H] {p : A →* G} {j : (B.hermitian d).group →* A}
    {q : H →* C} {φ : H →* A} {η : C →* G}
    {m n : ℕ} [Fact m.Prime] [Fact n.Prime] {x : Place B ℚ_[n]} {w : Place B ℚ_[m]}
    {R : Type} [Field R]

omit [T2Space G] [TotallyDisconnectedSpace G] in
set_option maxHeartbeats 780000 in
theorem near_at_pair [CharZero D] (D₀ : Factor (GroupSp (Fin 3) R) G)
    (E : Factor (GroupSp (Fin 3) P) G)
    (a : AuxiliaryFactor p j w) (b : AuxiliaryFactor p j x)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (norms : SumOfNorms D)
    (onto : Function.Surjective p) (op : IsOpenMap p) (proper : IsProperMap p) (dense : DenseRange j)
    (ct : Continuous φ) (square : ∀ h, p (φ h) = η (q h))
    (aw : ∀ g, D₀.proj (a.incl g) = 1) (bw : ∀ g, E.proj (a.incl g) = 1)
    (U : OpenSubgroup G) (cp : IsCompact (U : Set G)) (surj : Function.Surjective q)
    (loc : Factor (GroupSp (Fin 2) ℚ_[n]) C)
    (compat : ∀ c, η (loc.incl (loc.proj c)) = b.part (η c))
    (emb : IsEmbedding (η.comp loc.incl)) (image : (η.comp loc.incl).range = (x.coordinate d).map b.incl)
    (π : Hermitian.Projection B d (p.comp j)) (hk : π.π.ker ≤ D₀.proj.ker)
    (hk' : π.π.ker ≤ E.proj.ker) (hk'' : π.π.ker ≤ b.part.ker)
    (diag : ∀ g ∈ B.stabilizer d, j g ∈ φ.range) :
    Line.Near D₀ E (Kernel.adelic (Coeff ℓ) onto (ker_inner p)) (restrictX (Coeff ℓ) ct square) := by
  let s := j (B.basePoint d)
  have sw : a.proj (p s) = twoSigns ℚ_[m] :=
    (a.atRational _).trans (w.rational_point d)
  have sv : b.proj (p s) = twoSigns ℚ_[n] :=
    (b.atRational _).trans (x.rational_point d)
  have ref : SplitReflection p a.toFactor b.toFactor s :=
    reflection_at a.central b.central b.emb.continuous sw
  let z := Units.mk0 (n : ℚ_[n]) (padic_nz n)
  have nz : z.val ≠ 1 := by
    intro h
    have g : ‖z.val‖ < 1 := Padic.norm_p_lt_one
    rw [h,norm_one] at g
    exact lt_irrefl _ g
  obtain ⟨h,_,torusH,_,hh,_⟩ := auxiliary_tori (v := b.toFactor) onto sv z nz (padic_lim n)
  have inside : p h ∈ (η.comp loc.incl).range := by
    rw [image,hh]
    exact ⟨_,x.coordinate_mem d z,rfl⟩
  refine Line.near_of_coordinates D₀ E onto op ct square dense proper ref torusH aw bw
    U.toSubgroup cp (U.isOpen.mem_nhds U.one_mem) b.cont surj loc compat emb inside ?_
  intro V supp
  refine coordinate_at π h₁ h₂ norms b.cont ?_ hk'' diag
  exact fun g hg => supp g (hk hg) (hk' hg)

end Abstract

structure TwoPrimePosition (u : UnitarySetup ρ U ℓ)
    (E : Factor (GroupSp (Fin 3) P) G) where
  inside : (u.x.coordinate d).map u.b.incl ≤ adelic ρ (B.stabilizer d)
  away : ∀ g, E.proj (u.a.incl g) = 1
  projection : (F →ₐ[ℚ] ℚ_[u.t]) → Hermitian.Projection B d ρ
  first : ∀ i, (projection i).π.ker ≤ (u.S.split i).proj.ker
  second : ∀ i, (projection i).π.ker ≤ E.proj.ker
  aux : ∀ i, (projection i).π.ker ≤ u.b.part.ker

variable {u : UnitarySetup ρ U ℓ} {E : Factor (GroupSp (Fin 3) P) G}

set_option maxHeartbeats 1000000 in
theorem TwoPrimePosition.near [CharZero D] (H : TwoPrimePosition u E)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (norms : SumOfNorms D)
    (onto : Function.Surjective (p ρ U)) (i : F →ₐ[ℚ] ℚ_[u.t]) :
    Line.Near (u.S.split i) E (Kernel.adelic (Coeff ℓ) onto (ker_inner (p ρ U)))
      (restrictX (Coeff ℓ) (q := subρ ρ (B.stabilizer d) U)
        (ψ := (adelic ρ (B.stabilizer d)).subtype) (submap_continuous ρ (B.stabilizer d) U cp)
        (submap_projection ρ (B.stabilizer d) U cp)) := by
  have props := properties ρ U cp dense
  let loc := u.b.toFactor.restrict (u.x.coordinateEquiv d) H.inside (coordinate_projection u.b)
  exact near_at_pair (η := (adelic ρ (B.stabilizer d)).subtype)
    (q := subρ ρ (B.stabilizer d) U) (j := j ρ U)
    (u.S.split i) E u.a u.b h₁ h₂ norms onto props.2.1 props.2.2
    (rational_dense ρ (cosetAction ρ U))
    (submap_continuous ρ (B.stabilizer d) U cp) (submap_projection ρ (B.stabilizer d) U cp)
    (u.away i) H.away U cp (subproperties ρ (B.stabilizer d) U cp).1 loc
    (u.b.toFactor.restrict_part _ _ _)
    (u.b.toFactor.restrict_embedding _ _ _ u.b.emb (u.x.coordinate_embedding d))
    (u.b.toFactor.restrict_image _ _ _) (H.projection i) (H.first i) (H.second i) (H.aux i)
    (fun g hg => ⟨_,submap_apply ρ (B.stabilizer d) U cp ⟨g,hg⟩⟩)

end
end ACSP.Arithmetic
