import ACSP.GoodPrimeGalois

/-! # Preserving a nontrivial norm-one translation at the division prime

After moving the auxiliary level, expand the eigenform in a simultaneous
eigenbasis. At least one term still moves. A function through the reduced
norm cannot be that term.
-/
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

theorem moved_unit_action {e : N.primes U p r.v → K₂}
    {f : Classes (G) U.toSubgroup → K₂} (hf : f ∈ cuspSpace (r := r) N (G) cu e)
    (ne : f ≠ 0) (different : r.v ≠ p)
    (du : DivisionLevel r.factor U.toSubgroup) (dv : DivisionLevel r.factor V.toSubgroup) :
    ∃ (u : N.primes V r.v r.v → K₂) (g : Y), g ∈ cuspSpace (r := r) N (G) cv u ∧
      CentralEigen P g ∧ g ≠ 0 ∧
      (∀ q : N.primes U p r.v, e q = u (restored h away q)) ∧
      ((∀ d ∈ principalUnits D, r.localNorm N d = 1 →
        localAction (G) K₂ dv.normalizes d g = g) →
        ∀ d ∈ principalUnits D, r.localNorm N d = 1 →
          localAction (G) K₂ du.normalizes d f = f) := by
  classical
  by_cases fix : ∀ d ∈ principalUnits D, r.localNorm N d = 1 →
      localAction (G) K₂ du.normalizes d f = f
  · obtain ⟨u,g,hg,cg,ng,_,same⟩ := moved_cuspidal P h away cu cv hf ne
    exact ⟨u,g,hg,cg,ng,same,fun _ => fix⟩
  push Not at fix
  obtain ⟨d,hd,one,move⟩ := fix
  obtain ⟨I,b,t,eig,kind⟩ := cuspidal_basis P cv r
  let B' := b.map (h.move (G) K₂)
  let T := (localAction (G) K₂ du.normalizes d).toLinearMap
  let M := LinearMap.ker (T - LinearMap.id)
  obtain ⟨i,hi,out⟩ : ∃ i, B'.repr f i ≠ 0 ∧ B' i ∉ M := by
    by_contra! all
    exact move (sub_eq_zero.mp (LinearMap.mem_ker.mp (EigenSupport.mem B' M all)))
  have moved : localAction (G) K₂ dv.normalizes d (b i) ≠ b i := by
    intro eq
    apply out
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change localAction (G) K₂ du.normalizes d (B' i) = B' i
    unfold B'
    rw [Basis.map_apply]
    refine Eq.trans ?_ (congrArg (h.move (G) K₂) eq)
    change translate _ _ _ _ _ = h.move _ _ (translate _ _ _ _ _)
    have comm : Commute (r.factor.incl d) a := (L.factor r.v).apart _ _ (away _ different)
    funext z
    rw [← out_eq' z,translate_apply (du.normalizes d),h.move_mk,h.move_mk,
      translate_apply (dv.normalizes d),mul_assoc,mul_assoc,comm.eq]
  obtain ⟨cusp,cent⟩ := (kind i).resolve_left (by
    rintro ⟨χ,hχ⟩
    apply moved
    change translate _ _ _ _ (b i) = b i
    funext z
    rw [← out_eq' z,translate_apply (dv.normalizes d),hχ,hχ,map_mul,Place.trivial_norm one,mul_one])
  refine ⟨t i,b i,cusp,cent,b.ne_zero i,fun q => ?_,fun all => (moved (all d hd one)).elim⟩
  have diag (j) : hecke K₂ (G) U.toSubgroup (Norms.operator cu q).S (B' j) =
      t j (restored h away q) • B' j := by
    unfold B'
    rw [Basis.map_apply,h.hecke_move _ _ (same_operator h away cu cv q),← map_smul]
    exact congrArg (h.move (G) K₂) (eig j (restored h away q))
  exact EigenSupport.coefficient B' _ _ diag (hf.2 q) hi

end
end ACSP.LocalGroups

