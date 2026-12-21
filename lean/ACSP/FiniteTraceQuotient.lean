import ACSP.FiniteHeckeTable

/-! # The smallest quotient recording all translates of a trace

For a locally constant class function on a profinite group the subgroup
fixing the function by left translation is open and normal. Thus the
finite quotient can keep every required inertia group trivial. -/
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


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
namespace TracePrecision
local notation "O" => order (PadicAlgCl 2)
local notation "k₂" => AlgebraicClosure (ZMod 2)
variable {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
    {a : N.primes V p p → PadicAlgCl 2}

variable {G S : Type} [Group G] [CommRing S] (t : G → S)

def traceStabilizer : Subgroup G where
  carrier := {g | ∀ x, t (g*x) = t x}
  one_mem' := fun x => by rw [one_mul]
  mul_mem' := fun {x y} h k g => by rw [mul_assoc,h,k]
  inv_mem' := fun {x} h g => by simpa using (h (x⁻¹*g)).symm

theorem trace_normal (ps : TwoLines.PseudoTrace t) : (traceStabilizer t).Normal := by
  constructor
  intro x hx y z
  rw [mul_assoc,mul_assoc,ps.cyclic y,mul_assoc x,hx,mul_assoc,ps.cyclic y⁻¹,
    mul_assoc,mul_inv_cancel,mul_one]

omit [CommRing S] in
theorem trace_open [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (lc : IsLocallyConstant t) : IsOpen (traceStabilizer t : Set G) := by
  let A := {x : G × G | t (x.1*x.2) = t x.2}
  have op : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h := lc.comp_continuous (show Continuous (fun z : G × G => z.1*z.2) from continuous_fst.mul continuous_snd)
    have k := lc.comp_continuous (show Continuous (fun z : G × G => z.2) from continuous_snd)
    filter_upwards [h.eventually_eq x,k.eventually_eq x] with y hy hz
    exact hy.trans (hx.trans hz.symm)
  have eq : (traceStabilizer t : Set G) = (Prod.fst '' Aᶜ)ᶜ := by
    ext x
    change (∀ y, t (x*y) = t y) ↔ _
    simp [A,Set.mem_image]
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ op.isClosed_compl).isOpen_compl

theorem finite_class_function (ps : TwoLines.PseudoTrace t)
    [hn : (traceStabilizer t).Normal] :
    ∃ u : G ⧸ traceStabilizer t → S, TwoLines.PseudoTrace u ∧
      ∀ x, u (QuotientGroup.mk' (traceStabilizer t) x) = t x := by
  let U := traceStabilizer t
  let π := QuotientGroup.mk' U
  choose f eq using QuotientGroup.mk'_surjective U
  let u := t ∘ f
  have matchAt (x) : u (π x) = t x := by
    have h : f (π x) / x ∈ U := QuotientGroup.eq_iff_div_mem.mp (eq (π x))
    simpa only [u,Function.comp_apply,div_mul_cancel] using h x
  unfold π at matchAt
  refine ⟨u,⟨?_,?_,?_⟩,matchAt⟩
  · simpa only [map_one,ps.two] using matchAt 1
  · intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective U x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective U y
    rw [← map_mul,← map_mul,matchAt,matchAt,ps.cyclic]
  intro x y z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective U x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective U y
  obtain ⟨c,rfl⟩ := QuotientGroup.mk'_surjective U z
  simp only [← map_mul,matchAt]
  exact ps.triple a b c

theorem LevelTraces.tables (h : LevelTraces a) : FiniteTables a := by
  obtain ⟨_,_,_,hit⟩ := h 0
  choose b val _ using fun q => (hit q).1
  refine ⟨b,val,?_⟩
  intro n
  obtain ⟨T,lc,ps,agree⟩ := h n
  have norm := trace_normal T ps
  obtain ⟨u,pu,ev⟩ := finite_class_function T ps
  refine ⟨traceStabilizer T,norm,trace_open _ lc,fun q _ hi => (agree q).2 _ hi,
    HeckeTable.of_trace u pu ?_⟩
  intro q
  obtain ⟨x,hx,eq⟩ := (agree q).1
  rw [ev,eq,show x = b q from Subtype.ext (hx.trans (val q).symm)]

end TracePrecision
end
end ACSP.LocalGroups
