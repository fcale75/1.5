import ACSP.OneLevelHecke

/-! # Galois comparison for one finite-level quaternionic eigenform -/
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
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z) {e : K₂ ≃+* ℂ}

omit [NumberField F] in
theorem generated_by_form {W : Submodule ℂ (L.H → ℂ)} (c : ComplexConstituent Γ W)
    {f : L.H → ℂ} (mem : f ∈ W) (nz : f ≠ 0) :
    cyclic (regular L.H ℂ) f = W := by
  refine c.simple _ (Submodule.span_le.mpr ?_) (Generation.orbit_stable _ _)
    ((Submodule.ne_bot_iff _).mpr ⟨f,(generator _ _).property,nz⟩)
  rintro _ ⟨g,rfl⟩
  exact c.stable g f mem

theorem moved_on_generator {W : Submodule ℂ (L.H → ℂ)} {f : L.H → ℂ}
    (gen : cyclic (regular L.H ℂ) f = W)
    (moved : ∃ d ∈ principalUnits D, r.localNorm N d = 1 ∧
      ∃ z ∈ W, ∃ y, z (y * r.factor.incl d) ≠ z y) :
    ∃ d ∈ principalUnits D, r.localNorm N d = 1 ∧
      ∃ y, f (y*r.factor.incl d) ≠ f y := by
  by_contra! fix
  obtain ⟨d,hd,nd,z,hz,w,move⟩ := moved
  let T := (regular L.H ℂ (r.factor.incl d)).toLinearMap - LinearMap.id
  have le : W ≤ T.ker := by
    rw [← gen]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    funext y
    change f (y * r.factor.incl d * g) = f (y*g)
    let h := r.factor.proj g
    have eq : g⁻¹ * r.factor.incl d * g = r.factor.incl (h⁻¹*d*h) := by
      simpa only [map_inv,inv_inv,h] using r.factor.conjugate_incl g⁻¹ d
    have one : r.localNorm N (h⁻¹*d*h) = 1 := by rw [map_mul,map_mul,nd,map_inv,mul_one,inv_mul_cancel]
    have t := fix _ (principal_conjugate h hd) one (y*g)
    rw [← eq,← mul_assoc,← mul_assoc,mul_inv_cancel_right] at t
    exact t
  exact move (congrFun (sub_eq_zero.mp (LinearMap.mem_ker.mp (le hz))) w)

/-- Only one finite-level eigenform is tested. Its right translates generate
an infinite-dimensional irreducible representation. The level is full
at every place where this representation has integral invariants. -/
def OneLevelGalois (P : Points B N) (r : L.Place Dˣ) (e : K₂ ≃+* ℂ) : Prop :=
  ∀ (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)),
    Finite (Classes P.diagonal.range U.toSubgroup) →
    ∀ f : L.H → ℂ, f ≠ 0 → (∀ g ∈ U, ∀ y, f (y*g) = f y) →
    let W := cyclic (regular L.H ℂ) f
    ComplexConstituent P.diagonal.range W →
    (∀ v, (∃ h ∈ W, h ≠ 0 ∧ sphericalFunction L v h) → L.Full U v) →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u y, f (y * P.scalar u) = (χ u).val * f y) →
    (∃ d ∈ principalUnits D, r.localNorm N d = 1 ∧ ∃ y, f (y*r.factor.incl d) ≠ f y) →
    ∀ a, levelEigen N r.v cp f a →
    ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q : N.primes U r.v r.v,
        (R).inertia q.val ≤ ρ.ker ∧ e (ρ ((R).frob q.val)).val.trace = a q ∧
        e (ρ ((R).frob q.val)).val.det = (q.val.asIdeal.absNorm : ℂ) *
          (χ (N.ν (Norms.operator cp q).element)).val) ∧
      ((R).wild r.v ≤ ρ.ker →
        ∃ h ∈ W, h ≠ 0 ∧ ∀ d ∈ principalUnits D, ∀ y, h (y*r.factor.incl d) = h y)

theorem OneLevelGalois.complex (hd : B.definite) (law : B.NormTheorem)
    (forms : OneLevelGalois J.points r e) : ComplexGalois J.points r e := by
  intro W c χ smooth fin rat scalar moved
  have fc := fun U => J.points.finite_at_level J.compact_normOne hd law U r.v
  obtain ⟨U,cp,f,hf,nf,fix,full,eigen⟩ := eigen_at_level W c fc
  obtain ⟨a,eig⟩ := eigen Z.norms r.v
  have gen := generated_by_form c hf nf
  have level := forms U cp (fc U) f nf fix
  dsimp only at level
  rw [gen] at level
  obtain ⟨ρ,ct,good,tame⟩ := level c full χ smooth fin rat
    (scalar f hf) (moved_on_generator gen moved) a eig
  exact ⟨ρ,ct,fun v ne odd => complex_from_level J odd ne cp hf nf fix
    (full v) eig (scalar f hf) good,tame⟩

end
end ACSP.LocalGroups
