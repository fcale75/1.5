import ACSP.LocalClassSimple
import ACSP.DivisionLevel

/-! # Translations at a division place preserve the cuspidal Hecke eigenspaces -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset Weil
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {R : Reciprocity F}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {K : Type} [Field K] [CharZero K]
local notation "Y" => Classes Γ V.toSubgroup → K
local notation "K₂" => PadicAlgCl 2
local notation "S" => principalUnits D
local notation "ν" => r.localNorm N
local notation "Pl" => HeightOneSpectrum (𝓞 F)


variable [Fintype (Classes Γ V.toSubgroup)] (cv : IsCompact (V : Set L.H))

omit [NumberField F] [CharZero K] [Fintype (Classes Γ V.toSubgroup)] in
theorem normal_hecke {a : L.H} (ha : a ∈ Subgroup.normalizer (V : Set L.H)) (x : Y) :
    hecke K Γ V.toSubgroup (wholeCoset cv a).S x =
      ((wholeCoset cv a).S.card : K) • translate K Γ V.toSubgroup a x := by
  let Q := wholeCoset cv a
  funext c
  change (∑ d ∈ Q.S, x (DoubleCoset.mk Γ V.toSubgroup (c.out*d))) = (Q.S.card : K) * x (DoubleCoset.mk Γ V.toSubgroup (c.out*a))
  have term (d) (hd : d ∈ Q.S) : DoubleCoset.mk Γ V.toSubgroup (c.out*d) = DoubleCoset.mk Γ V.toSubgroup (c.out*a) := by
    obtain ⟨u,hu,v,hv,eq⟩ := mem_doubleCoset.mp (Q.inside d hd)
    change d = u*a*v at eq
    apply Eq.symm
    apply DoubleCoset.eq.mpr
    exact ⟨1,Γ.one_mem,_,V.mul_mem ((Subgroup.mem_normalizer_iff''.mp ha u).mp hu) hv,by
      rw [eq]; simp [mul_assoc]⟩
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun d hd => congrArg x (term d hd)

include cv in
theorem OrthogonalToNorms.translated (sq : SquareFactors Γ)
    {a : L.H} (ha : a ∈ Subgroup.normalizer (V : Set L.H)) {x : Y}
    (h : OrthogonalToNorms (U := V) N x) :
    OrthogonalToNorms (U := V) N (translate K Γ V.toSubgroup a x) := by
  intro g
  obtain ⟨χ,form⟩ := g.property
  have e := form.coefficient_hecke (wholeCoset cv a) sq x
  rw [normal_hecke cv ha,map_smul,h g,mul_zero,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr (wholeCoset cv a).positive.ne')

variable (N) (Γ) (a : N.primes V p r.v → K)

def cuspSpace : Submodule K (Classes Γ V.toSubgroup → K) where
  carrier := {x | OrthogonalToNorms (U := V) N x ∧ ∀ q,
    hecke K Γ V.toSubgroup (Norms.operator cv q).S x = a q • x}
  zero_mem' := ⟨fun _ => map_zero _,fun _ => by rw [map_zero,smul_zero]⟩
  add_mem' {x y} hx hy := ⟨fun g => by rw [map_add,hx.1 g,hy.1 g,zero_add],
    fun q => by rw [map_add,hx.2,hy.2,smul_add]⟩
  smul_mem' c x hx := ⟨fun g => by rw [map_smul,hx.1 g,smul_zero],
    fun q => by rw [map_smul,hx.2,smul_comm]⟩

variable {N Γ}

theorem cusp_stable (sq : SquareFactors Γ) (div : DivisionLevel r.factor V.toSubgroup) :
    Stable (localAction Γ K div.normalizes) (cuspSpace N Γ cv a) := by
  intro g x hx
  refine ⟨hx.1.translated cv sq (div.normalizes g),fun q => ?_⟩
  let T := Norms.operator cv q
  change hecke K Γ V.toSubgroup T.S (translate K Γ V.toSubgroup (r.factor.incl g) x) =
    a q • translate K Γ V.toSubgroup (r.factor.incl g) x
  rw [commute_class T.representatives (div.normalizes g)
    (fun _ hd => T.away (L.disjoint q.property.second (r.chart g)) hd) x]
  rw [← map_smul,hx.2]

end
end ACSP.LocalGroups
