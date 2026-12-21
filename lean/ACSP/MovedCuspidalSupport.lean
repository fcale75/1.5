import ACSP.CuspidalTransport

/-! # Cuspidal Hecke support after moving the level at the auxiliary prime -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (P : Points B N)
local notation "G" => P.diagonal.range
local notation "Y" => Classes (G) V.toSubgroup → K₂
open Module
variable {a : L.H} (h : Transport U.toSubgroup V.toSubgroup a)
    (away : ∀ v, v ≠ p → (L.factor v).proj a = 1)
    [Fintype (Classes P.diagonal.range U.toSubgroup)]
    [Fintype (Classes P.diagonal.range V.toSubgroup)]
    (cu : IsCompact (U : Set L.H)) (cv : IsCompact (V : Set L.H))

def restored (h : Transport U.toSubgroup V.toSubgroup a)
    (away : ∀ v, v ≠ p → (L.factor v).proj a = 1) (q : N.primes U p r.v) : N.primes V r.v r.v :=
  ⟨q.val,q.property.split,q.property.odd,q.property.second,q.property.second,
    q.property.full.transport h (away _ q.property.first)⟩

theorem moved_cuspidal {e : N.primes U p r.v → K₂}
    {f : Classes (G) U.toSubgroup → K₂} (hf : f ∈ cuspSpace (r := r) N (G) cu e)
    (ne : f ≠ 0) :
    ∃ (u : N.primes V r.v r.v → K₂) (g : Y), g ∈ cuspSpace (r := r) N (G) cv u ∧
      CentralEigen P g ∧ g ≠ 0 ∧
      (∀ z (b : K₂), translate K₂ (G) U.toSubgroup (P.scalar z) f = b • f →
        translate K₂ (G) V.toSubgroup (P.scalar z) g = b • g) ∧
      ∀ q : N.primes U p r.v, e q = u (restored h away q) := by
  classical
  obtain ⟨I,b,t,eig,kind⟩ := cuspidal_basis P cv r
  let B' := b.map (h.move (G) K₂)
  have out := OrthogonalToNorms.outside cu (squareFactors_range B P.diagonal) hf.1 ne
  obtain ⟨i,hi,norm⟩ : ∃ i, B'.repr f i ≠ 0 ∧ b i ∉ normForms N (G) V K₂ := by
    by_contra! all
    apply out
    apply EigenSupport.mem B'
    intro i hi
    rw [show B' i = h.move (G) K₂ (b i) from Basis.map_apply _ _ _]
    exact move_norm_span h (Submodule.subset_span (all i hi))
  obtain ⟨cusp,cent⟩ := (kind i).resolve_left norm
  refine ⟨t i,b i,cusp,cent,b.ne_zero i,?_,fun q => ?_⟩
  · intro z v ev
    have hz (W : OpenSubgroup L.H) : P.scalar z ∈ Subgroup.normalizer (W : Set L.H) :=
      CentralTwist.central_normal fun x => (Subgroup.mem_center_iff.mp (P.central ⟨z,rfl⟩) x).symm
    have diag (j) : ∃ w : K₂, translate K₂ (G) V.toSubgroup (P.scalar z) (b j) = w • b j := by
      rcases kind j with ⟨ψ,hψ⟩|⟨_,cj⟩
      · refine ⟨(ψ (N.ν (P.scalar z))).val,?_⟩
        funext x
        rw [← out_eq' x,translate_apply (hz V),Pi.smul_apply,smul_eq_mul,hψ,hψ,
          map_mul,map_mul,Units.val_mul,mul_comm]
      obtain ⟨w,hw⟩ := cj z
      exact ⟨w.val,hw⟩
    choose w hw using diag
    have moved (j) : translate K₂ (G) U.toSubgroup (P.scalar z) (B' j) = w j • B' j := by
      unfold B'
      rw [Basis.map_apply,← map_smul,← hw]
      funext x
      rw [← out_eq' x,translate_apply (hz U),h.move_mk,h.move_mk,translate_apply (hz V),
        mul_assoc,mul_assoc,Subgroup.mem_center_iff.mp (P.central ⟨z,rfl⟩) a]
    rw [EigenSupport.coefficient B' _ w moved ev hi]
    exact hw i
  have diag (j) : hecke K₂ (G) U.toSubgroup (Norms.operator cu q).S (B' j) =
      t j (restored h away q) • B' j := by
    unfold B'
    rw [Basis.map_apply,h.hecke_move _ _ (same_operator h away cu cv q),← map_smul]
    exact congrArg (h.move (G) K₂) (eig j (restored h away q))
  exact EigenSupport.coefficient B' _ _ diag (hf.2 q) hi

end
end ACSP.LocalGroups
