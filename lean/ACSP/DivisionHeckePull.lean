import ACSP.DivisionRefinement

/-! # Hecke representatives for two levels differing at a division place -/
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

namespace OnlyAt
variable (h : OnlyAt r V U) (cp : IsCompact (U : Set L.H)) (cv : IsCompact (V : Set L.H))
    (q : N.primes U p r.v)
local notation "T" => Norms.operator cp q
local notation "T₀" => Norms.operator cv (h.good q)


theorem rep_away (r : L.Place Dˣ) {q : N.primes U p r.v}
    {d : L.H} (hd : d ∈ (Norms.operator cp q).S) : r.factor.proj d = 1 := by
  obtain ⟨x,rfl⟩ := (Norms.operator cp q).local_support hd
  change L.G q.val at x
  change r.chart.symm ((L.factor r.v).proj ((L.factor q.val).incl x)) = 1
  rw [L.disjoint q.property.second.symm,map_one]

include h in
theorem inside {d : L.H} (hd : d ∈ (T).S) :
    d ∈ doubleCoset (T).element V.toSubgroup V.toSubgroup := by
  obtain ⟨u,rfl⟩ := (T).support hd
  refine mem_doubleCoset.mpr ⟨_,h.away _ ((T).level _ u.property) ?_,1,V.one_mem,(mul_one _).symm⟩
  change r.chart.symm ((L.factor r.v).proj ((L.factor q.val).incl ((L.factor q.val).proj u.val))) = 1
  rw [L.disjoint q.property.second.symm,map_one]

include h cv in
theorem unique (x : L.H) (hx : x ∈ doubleCoset (T).element V.toSubgroup V.toSubgroup) :
    ∃! y, y ∈ (T).S ∧ y⁻¹*x ∈ V.toSubgroup := by
  have up (z : L.H) (hz : z ∈ doubleCoset (T).element V.toSubgroup V.toSubgroup) :
      z ∈ doubleCoset (T).element U.toSubgroup U.toSubgroup := by
    obtain ⟨u,hu,v,hv,e⟩ := mem_doubleCoset.mp hz
    exact mem_doubleCoset.mpr ⟨_,h.le hu,_,h.le hv,e⟩
  obtain ⟨d,hd,dx⟩ := ((T₀).unique x hx).exists
  obtain ⟨y,hy,yd⟩ := ((T).unique d (up d ((T₀).inside d hd))).exists
  have small : y⁻¹*d ∈ V := h.away _ yd (by
    rw [map_mul,map_inv,rep_away cp r hy,rep_away cv r hd,inv_one,one_mul])
  have yx : y⁻¹*x ∈ V.toSubgroup := by simpa only [mul_assoc,mul_inv_cancel_left] using V.mul_mem small dx
  refine ⟨y,⟨hy,yx⟩,fun z hz => ?_⟩
  exact ((T).unique x (up x hx)).unique ⟨hz.1,h.le hz.2⟩ ⟨hy,h.le yx⟩

omit [CharZero K] in
theorem pull (f : Classes Γ U.toSubgroup → K) :
    hecke K Γ V.toSubgroup (T₀).S (f ∘ forgetLevel Γ V.toSubgroup U.toSubgroup) =
      hecke K Γ U.toSubgroup (T).S f ∘ forgetLevel Γ V.toSubgroup U.toSubgroup := by
  have un := h.unique cp cv q
  rw [hecke_eq_of_representatives (T₀).inside (T₀).unique (fun d hd => h.inside cp q hd) un]
  exact pull_hecke h.le (.of_double_coset _ (fun _ hd => h.inside cp q hd) un) (T).representatives f

end OnlyAt
end
end ACSP.LocalGroups
