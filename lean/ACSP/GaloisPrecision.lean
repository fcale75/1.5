import ACSP.GaloisFamily

/-!
# Simultaneous Chebotarev comparison at arbitrary precision

Reduce all the representations modulo 2^(n+1), with the denominator
dividing 2^n. Intersect the common kernel with the kernel of the sign
character. The resulting quotient retains a nontrivial inertia element
at p even though its image in the first quotient is trivial.
-/
namespace ACSP.Hecke.GaloisFamily
open Matrix OddDivision
noncomputable section

variable {K Q I k L V W : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    [Field k] [CharP k 2] [Finite I] [Group W]
    [AddCommGroup V] [Module k V] [AddCommGroup L] [Module (order K) L]
    {σ : order K →+* k} {red : L →ₛₗ[σ] V} {t : Q → V →ₗ[k] V}
    (P : GaloisFamily K I Q)
    (D : Systems σ (algebraMap (order K) K) red t I W)

theorem all_precisions (he : D.eig = P.eig) : AllPrecisions D P.sign := by
  intro d nd
  obtain ⟨n,a,ha⟩ := denominator P.decay nd
  let M := (reduction P.ρ (modulus K (n+1))).ker
  let H := M ⊓ P.ε.ker
  have op : IsOpen (M : Set P.Γ) := P.open_kernel _
  have oh : IsOpen (H : Set P.Γ) := op.inter (P.lc.isOpen_fiber 1)
  let π := QuotientGroup.mk' H
  let χ := QuotientGroup.lift H P.ε (show H ≤ P.ε.ker from inf_le_right)
  let forget := QuotientGroup.map H M (MonoidHom.id _) (show H ≤ M from inf_le_left)
  refine ⟨P.Γ ⧸ H,P.Γ ⧸ M,inferInstance,inferInstance,H.quotient_finite_of_isOpen oh,
    M.quotient_finite_of_isOpen op,⟨{
      frob := fun q => π (P.frob q)
      unram := forget
      epsilon := fun x => bit (χ x)
      mult := fun x y => by rw [map_mul,bit_mul]
      at_prime := fun _ => rfl
      ramified := ?_
      chebotarev := frobenius_classes P.frob P.density H oh
      traces := ?_
    }⟩⟩
  · obtain ⟨g,hg,e⟩ := P.ramified
    refine ⟨π g,?_,e⟩
    change QuotientGroup.mk' M g = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    apply MonoidHom.mem_ker.mpr
    funext i
    change GeneralLinearGroup.map _ (P.ρ i g) = 1
    rw [MonoidHom.mem_ker.mp (P.unram i hg),map_one]
  · intro q q' h i
    have close := trace_conj P.ρ (modulus K (n+1)) (x := P.frob q) (y := P.frob q') h i
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp close
    refine ⟨a*2*b,by rw [map_mul,map_mul,map_ofNat,CharTwo.two_eq_zero,mul_zero,zero_mul],?_⟩
    rw [he]
    unfold eig
    rw [hb,pow_succ,ha,mul_assoc,mul_assoc,mul_assoc]

end
end ACSP.Hecke.GaloisFamily
