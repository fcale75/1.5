import ACSP.GoodDegree

/-!
# Hecke eigenvalues of characters of the reduced norm

The transformation rule on the class set forces the character to
kill norms from both sides of the double quotient. Hence every term
in the Hecke sum has the same value.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p r : HeightOneSpectrum (𝓞 F)}
    {K : Type} [Field K]
    {χ : 𝔸ᶠ[F]ˣ →* Kˣ} {f : Classes Γ U.toSubgroup → K}

def NormForm (N : Norms (F := F) L) (χ : 𝔸ᶠ[F]ˣ →* Kˣ)
    (f : Classes Γ U.toSubgroup → K) : Prop :=
  ∀ x, f (DoubleCoset.mk Γ U.toSubgroup x) = (χ (N.ν x)).val

namespace NormForm
variable (h : NormForm N χ f)
include h

theorem trivial {x : L.H} (m : x ∈ Γ ∨ x ∈ U) : χ (N.ν x) = 1 := by
  have e : DoubleCoset.mk Γ U.toSubgroup 1 = DoubleCoset.mk Γ U.toSubgroup x := by
    apply DoubleCoset.eq.mpr
    rcases m with m|m
    · exact ⟨x,m,1,U.one_mem,by simp⟩
    exact ⟨1,Γ.one_mem,x,m,by simp⟩
  apply Units.ext
  rw [← h,← e,h,map_one,map_one]

theorem finite [Finite (Classes Γ U.toSubgroup)] : (Set.range χ).Finite := by
  apply Set.Finite.of_finite_image (f := Units.val) _ Units.val_injective.injOn
  apply (Set.finite_range f).subset
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  obtain ⟨x,rfl⟩ := N.onto y
  exact ⟨_,h x⟩

theorem locally_constant : IsLocallyConstant χ := by
  have op := open_norm N.ν N.continuous N.onto _ U.isOpen
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have mem : a⁻¹*a ∈ N.ν '' (U : Set L.H) := ⟨1,U.one_mem,by simp⟩
  filter_upwards [(op.preimage (continuous_const.mul continuous_id)).mem_nhds mem] with b hb
  obtain ⟨x,hx,e⟩ := show a⁻¹*b ∈ N.ν '' (U : Set L.H) from hb
  have eq := h.trivial (Or.inr hx)
  rw [e,map_mul,map_inv,inv_mul_eq_one] at eq
  exact eq.symm

theorem positive {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} (P : Points B N) (hΓ : Γ = P.diagonal.range)
    (hd : B.definite) (norm : B.NormTheorem) (a : Fˣ) (pos : ∀ σ : F →+* ℝ, 0 < σ a.val) :
    χ ((data F).δ a) = 1 := by
  obtain ⟨x,rfl⟩ := (B.norm_units_iff hd norm a).mpr pos
  rw [← P.rational_norm]
  exact h.trivial (Or.inl (hΓ.symm ▸ (show P.diagonal x ∈ P.diagonal.range from ⟨x,rfl⟩)))

theorem term (q : HeckePlace U.toSubgroup) (x d : L.H) (hd : d ∈ q.S) :
    f (DoubleCoset.mk Γ U.toSubgroup (x*d)) =
      f (DoubleCoset.mk Γ U.toSubgroup x) * (χ (N.ν q.element)).val := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_doubleCoset.mp (q.inside _ hd)
  rw [h,h]
  simp only [map_mul,h.trivial (Or.inr hu),h.trivial (Or.inr hv),one_mul,mul_one,Units.val_mul]

theorem eigen_at (q : HeckePlace U.toSubgroup) :
    hecke K Γ U.toSubgroup q.S f = ((q.S.card : K) * (χ (N.ν q.element)).val) • f := by
  funext c
  rw [← out_eq' c,hecke_apply q.representatives,Pi.smul_apply,smul_eq_mul,
    Finset.sum_congr rfl (h.term q c.out),Finset.sum_const,nsmul_eq_mul]
  ring

theorem eigen (cp : IsCompact (U : Set L.H)) (q : N.primes U p r) :
    hecke K Γ U.toSubgroup (Norms.operator cp q).S f =
      ((q.val.asIdeal.absNorm + 1 : K) * (χ (N.ν (Norms.operator cp q).element)).val) • f := by
  rw [h.eigen_at,Norms.degree,Nat.cast_add,Nat.cast_one]

end NormForm
end
end ACSP.LocalGroups
