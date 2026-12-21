import ACSP.BlockSimilarity
import ACSP.SimilarSurface
import ACSP.FullSimilitudes

/-! # Rational similarity identifies the full groups away from the auxiliary prime -/
namespace ACSP.Picard.Sim.Away
open NumberField IsDedekindDomain Matrix Shear Local
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] {t : ℕ}
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
variable {H J : Mat (QuadraticAlgebra F a 0)} {s : F}
    (A : GL (Fin 3) (QuadraticAlgebra F a 0)) (ns : s ≠ 0)
local notation "g" => points t a (1,A)

include ns A in
theorem local_similarity (sim : pullForm («E» := E) A J = ι s • H)
    (v : HeightOneSpectrum (𝓞 F)) (h : (t : 𝓞 F) ∉ v.asIdeal)
    (x : Space F) :
    MulAut.conj g x ∈ equations v J ↔ x ∈ equations v H := by
  let i := algebraMap F (v.adicCompletion F)
  let f := (Pairing.embed i a).mapMatrix (m := Fin 3)
  apply Pairing.subgroup_conj (mulAt v) (matAt v) _ _ _ _ _
    _ ((map_ne_zero i).mpr ns)
  · unfold Pairing.transform
    rw [entries v h]
    have e := congrArg Matrix.transpose sim
    rw [pullForm,transpose_mul,transpose_mul,transpose_transpose,transpose_smul,
      ← Matrix.mul_assoc] at e
    change Pairing.dual (f A.val) * f Jᵀ * f A.val = i s • f Hᵀ
    unfold f
    rw [Pairing.dual_embed,← map_mul,← map_mul,e,Pairing.scalar_embed]
  rw [entries v h]
  exact (Matrix.scalar_commute _ (fun y => Commute.all _ y) A.val).symm.map _

include ns A in
theorem full_similarity (sim : pullForm («E» := E) A J = ι s • H)
    (x : Space F) :
    MulAut.conj g x ∈ (full t J).T ↔ x ∈ (full t H).T := by
  simp only [full,Subgroup.mem_inf,Subgroup.mem_iInf,MonoidHom.mem_ker]
  refine and_congr (and_congr (forall_congr' fun u => ?_) (forall_congr' fun v => ?_))
    (forall_congr' fun v => local_similarity A ns sim v.val v.property x)
  · rw [MulAut.conj_apply,map_mul,map_mul,map_inv,scalar_at_prime u.val u.property,
      inv_one,mul_one,one_mul]
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,matrix_at_prime v.val v.property,
    inv_one,mul_one,one_mul]

include ns A in
theorem full_spectral (sim : pullForm («E» := E) A J = ι s • H)
    [Fact t.Prime] {k I : Type} [Field k]
    {σ : I → QuadraticAlgebra F a 0 →+* ℚ_[t]} (i : I)
    (h : (full t H).spectral k σ) : (full t J).spectral k σ := by
  let e := guEquiv A ((map_ne_zero ι).mpr ns) sim
  let b : Pairs E := (1,A)
  have eq : (full t J).T = (full t H).T.map (MulAut.conj g).toMonoidHom := by
    ext y
    obtain ⟨x,rfl⟩ := (MulAut.conj g).surjective y
    rw [full_similarity A ns sim]
    exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨z,hz,ez⟩ => (MulAut.conj g).injective ez ▸ hz⟩
  let c : ((full t H).T.map (MulAut.conj g).toMonoidHom) ≃ₜ* (full t J).T := {
    toMulEquiv := MulEquiv.subgroupCongr eq.symm
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let v : (full t H).T ≃ₜ* (full t J).T :=
    (conjEquiv g (full t H).T).trans c
  let r := atSplit σ (fun _ => 1)
  refine Ambient.transport (full t H) (full t J) i h e v ?_ (r b) ?_
  · intro γ
    apply Subtype.ext
    change MulAut.conj (points t a b) (points t a γ.val) =
      points t a (MulAut.conj b γ.val)
    rw [MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
  intro γ
  change r (MulAut.conj b γ.val) * r b = r b * r γ.val
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,inv_mul_cancel_right]

end
end ACSP.Picard.Sim.Away
