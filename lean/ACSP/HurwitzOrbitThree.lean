import ACSP.HurwitzPacked

/-! # A cocycle on the twisted even functions at 3

The matrices and translation are in the order of the finite Weil
calculation. Each coefficient uses two bits in the basis 1,t⁵
where t⁴=t+1. Coordinate zero is in the low bits.
-/
namespace ACSP.Hurwitz.Machine
open Words

def three : Data where
  logWidth := 5
  shift := 0x462a309
  a := 0xda425280db1317c09b036740cb4362505a036a981b036fc81a0d0c4a0b0d4d1f03098c7d034c8d294005adaa6001bdbf20659434282185353c059637940186368505b6b60181b6f600806c2c23e02d3d33a0426b02f8132f43e816da02a606db03f2059630a7818634f280000000600000002
  ai := 0x1ce2455009e3115418f04a2a08e41f3f04e04ff981e01ea880e1c94540e09c5150718922a8248c73fc004f3fe6001e7aa20471c7e7812492a28071c751402492545073cf2008279e700c03c7267e0392722a0463c87f81239c2a813ce07e6079e02a2071c70a2824924f3c0000000200000003
  b := 0x51478a4014528f100c3165180d3461480492714601c7245201e31c3980a349388068e79c402ce289101279639807286388079259a6028718b200c79c6980d2892c8039a7964038b286100080106200c00423006180118020800480002106200030423002084008030c100c0000000600000002
  bi := 0x5cb3e00019f7a00015bec80005badc00000001a6800000b2c177b2800066b7c000572ee000167ee000000000fa000000eb032b4a00037f5f0000b4ac8000f5fdc00000001158000004581d6eb000096ef400074cfa00025deb000000003240000037104acac0001fdfd0000000000200000003

set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

private theorem orbit0 : block three 0 14 = true := by decide +kernel
private theorem orbit14 : block three 14 14 = true := by decide +kernel
private theorem orbit28 : block three 28 14 = true := by decide +kernel
private theorem orbit42 : block three 42 14 = true := by decide +kernel
private theorem orbit56 : block three 56 14 = true := by decide +kernel
theorem three_valid : three.valid = true := by
  change ((relations three.left three.right).drop 0).all (fun q => q.f 0 == 0) = true
  refine blocks three 0 14 orbit0 ?_
  refine blocks three 14 14 orbit14 ?_
  refine blocks three 28 14 orbit28 ?_
  refine blocks three 42 14 orbit42 ?_
  refine blocks three 56 14 orbit56 ?_
  rw [List.drop_eq_nil_of_le (by decide +kernel)]
  rfl

theorem three_solution {k : Type} [Field k] [CharP k 2] (V : Rep.{0} k H)
    (read : ℕ → V) (h : Action V three read) :
    stack V (assignment V three read) = 0 :=
  closes V three read h three_valid

end ACSP.Hurwitz.Machine
