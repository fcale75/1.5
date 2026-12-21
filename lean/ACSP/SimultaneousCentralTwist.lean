import ACSP.CentralNewvector
import ACSP.CentralGaloisTwist
import ACSP.CuspidalConductor

/-! # A common exponent for the central twists on the two sides

The two characters need not be compared. We only use that both
orders are odd, then take a common odd multiple of them.
-/
namespace ACSP.FiniteIdeles.CentralTwist
open NumberField IsDedekindDomain Hecke Matrix QuadraticForms ClassSet LocalGroups Sp.Line
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero proper
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {p : ℕ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2))
    {P : Type} [NormedField P] [IsUltrametricDist P] [ProperSpace P]
    (ω : Pˣ →* (PadicAlgCl 2)ˣ)
    (prime : p.Prime) (odd : Odd p) (over : (p : 𝓞 F) ∈ v.asIdeal)
    (small : ‖(p:P)‖ < 1) (lc : IsLocallyConstant ω)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (sc : WildReciprocity.Scalar (quadraticReciprocity F) v ρ)

include prime odd over small lc ct sc in
theorem simultaneous :
    ∃ n : ℕ, (R).wild v ≤ (twist ρ n).ker ∧
      ∀ c : Pˣ, ‖c.val - 1‖ < 1 → ω c ^ (2*n+1) = 1 := by
  obtain ⟨a,_,tame⟩ := tame_twist ρ prime odd over ct sc
  obtain ⟨_,⟨b,rfl⟩,kill⟩ := principal_character_period odd small ω lc
  refine ⟨a+(2*a+1)*b,?_,?_⟩
  · intro g hg
    have hi : g ∈ (R).inertia v := by
      obtain ⟨x,hx,eq⟩ := hg
      exact ⟨x,LocalInertia.wild_inertia hx,eq⟩
    have central : centralChar ρ g = GeneralLinearGroup.det (ρ g) := by
      have e := MonoidHom.mem_ker.mp (cyclo_unramified (R) (fun _ => rfl) (odd_away odd over) hi)
      rw [centralChar,MonoidHom.div_apply,e,div_one,MonoidHom.comp_apply]
    have h : GeneralLinearGroup.scalar (Fin 2) (centralChar ρ g ^ a) * ρ g = 1 :=
      MonoidHom.mem_ker.mp (tame hg)
    have per : centralChar ρ g ^ (2*a+1) = 1 := by
      have det := congrArg GeneralLinearGroup.det h
      rw [map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin,← central,← pow_mul,
        mul_comm a,← pow_succ,map_one] at det
      exact det
    apply MonoidHom.mem_ker.mpr
    change GeneralLinearGroup.scalar (Fin 2) (centralChar ρ g ^ (a+(2*a+1)*b)) * ρ g = 1
    rw [pow_add,pow_mul,per,one_pow,mul_one,h]
  intro c hc
  rw [show 2*(a+(2*a+1)*b)+1 = (2*b+1)*(2*a+1) by ring,pow_mul,kill c hc,one_pow]

include prime odd over small lc ct sc in
theorem conductor_principal {Y : Type} [AddCommGroup Y] [Module K Y]
    (τ : GL (Fin 2) P →* Y ≃ₗ[K] Y)
    (central : ∀ c y, τ (GeneralLinearGroup.scalar (Fin 2) c) y = (ω c).val • y)
    (matchCond : ∀ n : ℕ, ∃ a, ArtinAt v (twist ρ n) a ∧ centralConductor τ ω n a)
    {O : Subring P} (bound : ∀ z ∈ O, ‖z‖ ≤ 1) {m : ℕ} (nz : (m:P) ≠ 0) (lt : ‖(m:P)‖ < 1) :
    ∃ y : Y, y ≠ 0 ∧ ∃ χ : Pˣ →* Kˣ,
      ∀ g ∈ principalGL O m, (χ (GeneralLinearGroup.det g)).val • τ g y = y := by
  obtain ⟨n,tame,kill⟩ := simultaneous ρ ω prime odd over small lc ct sc
  obtain ⟨a,artin,newform⟩ := matchCond n
  obtain ⟨y,ny,fix⟩ := newvector_principal τ ω bound nz lt central kill newform (artin.tame tame)
  exact ⟨y,ny,ω^n,fix⟩

end
end ACSP.FiniteIdeles.CentralTwist
