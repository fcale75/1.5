import ACSP.NormOrthogonality

/-!
# Removing the one-dimensional automorphic representations

Project a simultaneous eigenform onto each character of the reduced
norm and subtract the sum. The remainder has the same eigenvalues
and is orthogonal to every such character.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {K : Type} [Field K] [CharZero K] [Fintype (Classes Γ U.toSubgroup)]
    {χ : 𝔸ᶠ[F]ˣ →* Kˣ} {f : Classes Γ U.toSubgroup → K}

def OrthogonalToNorms (N : Norms (F := F) L) (f : Classes Γ U.toSubgroup → K) : Prop :=
  ∀ g : normForms N Γ U K, classCoefficient (U := U) g.val f = 0

variable (cp : IsCompact (U : Set L.H)) (sq : SquareFactors Γ)

include sq in
theorem NormForm.project_eigen (q : HeckePlace U.toSubgroup) (hf : NormForm N χ f)
    (x : Classes Γ U.toSubgroup → K) (a : K)
    (e : hecke K Γ U.toSubgroup q.S x = a • x) :
    hecke K Γ U.toSubgroup q.S (classCoefficient (U := U) f x • f) =
      a • (classCoefficient (U := U) f x • f) := by
  have h := hf.coefficient_hecke q sq x
  rw [e,map_smul,smul_eq_mul] at h
  rw [map_smul,hf.eigen_at,smul_smul,smul_smul,h,mul_comm]

variable {p r : HeightOneSpectrum (𝓞 F)}
include sq cp in
theorem Norms.separate [IsAlgClosed K] (V : Submodule K (Classes Γ U.toSubgroup → K))
    (norm : ∀ g ∈ normForms N Γ U K, g ∈ V)
    (other : ∀ x : Classes Γ U.toSubgroup → K, x ≠ 0 → OrthogonalToNorms N x →
      ∀ a : N.primes U p r → K,
        (∀ q, hecke K Γ U.toSubgroup (Norms.operator cp q).S x = a q • x) → x ∈ V) : V = ⊤ := by
  classical
  have := (N.independent cp sq K).finite
  let _ := Fintype.ofFinite (normForms N Γ U K)
  apply top_unique
  rw [← Norms.span (N := N) (p := p) (r := r) cp sq]
  apply Submodule.span_le.mpr
  rintro x ⟨_,a,e⟩
  change x ∈ V
  let b (g : normForms N Γ U K) := classCoefficient (U := U) g.val x • g.val
  let y := ∑ g, b g
  have mem : y ∈ V := V.sum_mem fun g _ => V.smul_mem _ (norm _ g.property)
  by_cases h : x-y = 0
  · rwa [sub_eq_zero.mp h]
  have hy : x-y ∈ V := by
    refine other _ h ?_ a ?_
    · intro g
      obtain ⟨χ,hg⟩ := g.property
      unfold y b
      rw [map_sub,map_sum,Finset.sum_eq_single g]
      · rw [map_smul,hg.coefficient (wholeCoset cp 1),smul_eq_mul,mul_one,sub_self]
      · intro j _ ne
        obtain ⟨ψ,hj⟩ := j.property
        rw [map_smul,hg.orthogonal cp sq hj (fun e => ne (Subtype.ext e.symm)),smul_zero]
      simp
    intro q
    unfold y
    rw [map_sub,e,smul_sub,map_sum,Finset.smul_sum]
    apply congrArg (a q • x - ·)
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨χ,hg⟩ := g.property
    exact hg.project_eigen sq _ x _ (e q)
  simpa only [sub_add_cancel] using V.add_mem hy mem

end
end ACSP.LocalGroups
