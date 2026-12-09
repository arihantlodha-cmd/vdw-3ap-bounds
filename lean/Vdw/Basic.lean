/-!
# Certificates for van der Waerden lower bounds W(r,3) > N

`ValidColoring N r c` : `c` colours `{1,…,N}` with colours `< r` and no monochromatic
3-term arithmetic progression `x, x+d, x+2d` (`d ≥ 1`) inside `{1,…,N}`.
`W(r,3) > N` is exactly `∃ c, ValidColoring N r c`.

A certificate is a list of colour classes, each given as a list of points `L` together with
its bitmask `M = ∑_{t ∈ L} 2^t`. `check` is a Boolean test; `check_sound` proves that a
passing certificate yields a valid colouring. Concrete certificates are then discharged by
`decide +kernel` (kernel evaluation only, no compiler trust).
-/

namespace Vdw

/-- No monochromatic 3-AP in `{1,…,N}` and all colours `< r`. -/
def ValidColoring (N r : Nat) (c : Nat → Nat) : Prop :=
  (∀ t, 1 ≤ t → t ≤ N → c t < r) ∧
  ∀ x d, 1 ≤ x → 1 ≤ d → x + 2 * d ≤ N → ¬ (c x = c (x + d) ∧ c x = c (x + 2 * d))

/-- bitmask of a list of naturals -/
def mask : List Nat → Nat
  | [] => 0
  | a :: l => 2 ^ a ||| mask l

theorem mask_testBit (L : List Nat) (t : Nat) : (mask L).testBit t = true → t ∈ L := by
  induction L with
  | nil => simp [mask]
  | cons a l ih =>
    intro h
    simp only [mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- class `L` (with mask `M`) has no 3-AP: for x < z in L with x+z even, (x+z)/2 ∉ M -/
def apFree (L : List Nat) (M : Nat) : Bool :=
  L.all fun x => L.all fun z => !(decide (x < z) && (x + z) % 2 == 0 && M.testBit ((x + z) / 2))

/-- index of the first mask containing `t` -/
def firstIdx : List Nat → Nat → Nat
  | [], _ => 0
  | m :: ms, t => if m.testBit t then 0 else firstIdx ms t + 1

/-- the colouring defined by a list of masks -/
def colorOf (ms : List Nat) (t : Nat) : Nat := firstIdx ms t

theorem firstIdx_spec (ms : List Nat) (t : Nat) (h : ms.any (fun m => m.testBit t) = true) :
    firstIdx ms t < ms.length ∧ (ms.getD (firstIdx ms t) 0).testBit t = true := by
  induction ms with
  | nil => simp at h
  | cons m ms ih =>
    by_cases hm : m.testBit t = true
    · simp [firstIdx, hm]
    · have hm' : m.testBit t = false := by simpa using hm
      have h' : ms.any (fun m => m.testBit t) = true := by simpa [hm'] using h
      obtain ⟨h1, h2⟩ := ih h'
      simp only [firstIdx, hm', Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact ⟨by omega, by simpa using h2⟩

/-- the whole certificate: classes as (list, mask) pairs -/
def check (N r : Nat) (cls : List (List Nat × Nat)) : Bool :=
  cls.length == r &&
  cls.all (fun p => mask p.1 == p.2 && apFree p.1 p.2) &&
  (List.range' 1 N).all (fun t => (cls.map Prod.snd).any (fun m => m.testBit t))

theorem apFree_spec (L : List Nat) (M : Nat) (h : apFree L M = true) (x d : Nat) (hd : 1 ≤ d)
    (hx : x ∈ L) (hz : x + 2 * d ∈ L) : M.testBit (x + d) = false := by
  unfold apFree at h
  rw [List.all_eq_true] at h
  have h2 := h x hx
  rw [List.all_eq_true] at h2
  have h3 := h2 (x + 2 * d) hz
  have e1 : (x + (x + 2 * d)) % 2 = 0 := by omega
  have e2 : (x + (x + 2 * d)) / 2 = x + d := by omega
  have e3 : x < x + 2 * d := by omega
  simp [e1, e2, e3] at h3
  exact h3

theorem check_sound (N r : Nat) (cls : List (List Nat × Nat)) (h : check N r cls = true) :
    ValidColoring N r (colorOf (cls.map Prod.snd)) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlen, hcls⟩, hcov⟩ := h
  rw [List.all_eq_true] at hcls hcov
  have cov : ∀ t, 1 ≤ t → t ≤ N → (cls.map Prod.snd).any (fun m => m.testBit t) = true := by
    intro t h1 h2
    apply hcov
    rw [List.mem_range']
    exact ⟨t - 1, by omega, by omega⟩
  -- the class picked for t contains t
  have key : ∀ t, 1 ≤ t → t ≤ N →
      ∃ p ∈ cls, colorOf (cls.map Prod.snd) t < cls.length ∧
        cls.getD (colorOf (cls.map Prod.snd) t) ([], 0) = p ∧ t ∈ p.1 ∧ p.2.testBit t = true ∧
        apFree p.1 p.2 = true := by
    intro t h1 h2
    obtain ⟨hlt, hbit⟩ := firstIdx_spec _ t (cov t h1 h2)
    simp only [List.length_map] at hlt
    have hi : colorOf (cls.map Prod.snd) t < cls.length := hlt
    let p := cls[colorOf (cls.map Prod.snd) t]'hi
    have hp : p ∈ cls := List.getElem_mem hi
    have hbit' : p.2.testBit t = true := by
      have : (cls.map Prod.snd).getD (firstIdx (cls.map Prod.snd) t) 0 = p.2 := by
        have hi' : firstIdx (cls.map Prod.snd) t < cls.length := hlt
        simp [List.getD_eq_getElem?_getD, colorOf, p, List.getElem?_eq_getElem hi']
      unfold colorOf at *
      rw [← this]; exact hbit
    have hc := hcls p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨p, hp, hi, ?_, ?_, hbit', hc.2⟩
    · simp [List.getD_eq_getElem?_getD, hi, p]
    · rw [← hc.1] at hbit'; exact mask_testBit _ _ hbit'
  refine ⟨?_, ?_⟩
  · intro t h1 h2
    obtain ⟨p, _, hi, _⟩ := key t h1 h2
    omega
  · intro x d hx hd hxd ⟨e1, e2⟩
    obtain ⟨p, _, _, gp, hxL, _, hap⟩ := key x hx (by omega)
    obtain ⟨q, _, _, gq, _, hqbit, _⟩ := key (x + d) (by omega) (by omega)
    obtain ⟨s, _, _, gs, hzL, _, _⟩ := key (x + 2 * d) (by omega) hxd
    rw [← e1] at gq
    rw [← e2] at gs
    have hqp : q = p := by rw [← gq, gp]
    have hsp : s = p := by rw [← gs, gp]
    subst hqp; subst hsp
    have := apFree_spec _ _ hap x d hd hxL hzL
    rw [hqbit] at this
    exact Bool.noConfusion this

/-- `W(r,3) > N`, stated without reference to the certificate format. -/
def WGt (r N : Nat) : Prop := ∃ c : Nat → Nat, ValidColoring N r c

theorem wgt_of_check (N r : Nat) (cls : List (List Nat × Nat)) (h : check N r cls = true) :
    WGt r N := ⟨_, check_sound N r cls h⟩

end Vdw
