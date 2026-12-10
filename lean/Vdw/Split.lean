import Vdw.Basic
/-! Split form of `check`: each colour class and the coverage condition are separate kernel checks,
so no single `decide` has to hold the whole certificate. Same soundness via `wgt_of_check`. -/
namespace Vdw

def classOK (p : List Nat × Nat) : Bool := mask p.1 == p.2 && apFree p.1 p.2

def covers (N : Nat) (ms : List Nat) : Bool :=
  (List.range' 1 N).all (fun t => ms.any (fun m => m.testBit t))

theorem check_of_parts (N r : Nat) (cls : List (List Nat × Nat)) (hlen : cls.length = r)
    (hcls : ∀ p ∈ cls, classOK p = true) (hcov : covers N (cls.map Prod.snd) = true) :
    check N r cls = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨hlen, ?_⟩, ?_⟩
  · intro p hp; simpa [classOK] using hcls p hp
  · simpa [covers, List.all_eq_true] using hcov

end Vdw
