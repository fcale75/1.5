import ACSP.ConjugateHecke
import ACSP.ConjugateDepth
import ACSP.AbsoluteSpectrum

/-!
# Transporting a classical eigenbasis by an element supported at p

All other good primes and their Hecke eigenvalues are unchanged.
The Galois representations can be kept literally the same. The
bound after twisting at the division prime is unchanged as well.
-/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke DoubleCoset
open Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F D k : Type} [Field F] [NumberField F] [NormedDivisionRing D] [Field k]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {r : L.Place Dˣ} {cp : IsCompact (U : Set L.H)}
    {cv : IsCompact (V : Set L.H)} {a : L.H}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

variable (h : Transport U.toSubgroup V.toSubgroup a)
    (away : ∀ v, v ≠ p → (L.factor v).proj a = 1)

omit [NumberField F] in
include h in
theorem Full.transport {v : Pl} (hu : L.Full U v) (ha : (L.factor v).proj a = 1) :
    L.Full V v := by
  constructor
  · intro x hx
    have eq : (L.factor v).proj (a*x*a⁻¹) = (L.factor v).proj x := by
      rw [map_mul,map_mul,map_inv,ha,one_mul,inv_one,mul_one]
    have mem := (h.inv x).mp hx
    rw [inv_inv] at mem
    change (L.factor v).proj x ∈ L.K v
    rw [← eq]
    exact hu.proj _ mem
  intro g hg
  have mem := (h _).mp (hu.incl g hg)
  have eq : a⁻¹ * (L.factor v).incl g * a = (L.factor v).incl g := by
    rw [mul_assoc,((L.factor v).apart g a ha).eq,inv_mul_cancel_left]
  rw [eq] at mem
  exact mem

def goodAt (h : Transport U.toSubgroup V.toSubgroup a)
    (away : ∀ v, v ≠ p → (L.factor v).proj a = 1) {w : Pl}
    (q : N.primes U p w) : N.primes V p w :=
  ⟨q.val,q.property.split,q.property.odd,q.property.first,q.property.second,
    q.property.full.transport h (away _ q.property.first)⟩

include h away in
theorem same_operator (cp : IsCompact (U : Set L.H)) (cv : IsCompact (V : Set L.H))
    {w : Pl} (q : N.primes U p w) :
    a⁻¹ * (Norms.operator cp q).element * a = (Norms.operator cv (goodAt h away q)).element := by
  have eq : Commute (Norms.operator cp q).element a :=
    (L.factor q.val).apart _ _ (away _ q.property.first)
  rw [mul_assoc,eq.eq,inv_mul_cancel_left]
  rfl

def Eigenforms.transport (h : Transport U.toSubgroup V.toSubgroup a)
    (away : ∀ v, v ≠ p → (L.factor v).proj a = 1) (ne : r.v ≠ p)
    (cp : IsCompact (U : Set L.H)) (E : Eigenforms k N R Γ p r cv) :
    Eigenforms k N R Γ p r cp where
  K := E.K
  decay := E.decay
  σ := E.σ
  surj := E.surj
  I := E.I
  B := E.B.map (h.move Γ E.K)
  ρ := E.ρ
  cont := E.cont
  unram := E.unram
  eigen l q := by
    rw [Module.Basis.map_apply,h.hecke_move _ _ (same_operator h away cp cv q),E.eigen,map_smul]
    rfl
  depth l n sc := by
    have comm (g : Dˣ) : Commute a (r.factor.incl g) :=
      ((L.factor r.v).apart (r.chart g) a (away _ ne)).symm
    rw [Module.Basis.map_apply]
    have e : h.move Γ E.K (E.B l) ∘ DoubleCoset.mk Γ U.toSubgroup =
        right E.K a (E.B l ∘ DoubleCoset.mk Γ V.toSubgroup) :=
      funext (h.move_mk (E.B l))
    rw [e]
    exact depth_translate comm (E.depth l n sc)

end
end ACSP.LocalGroups

