/-
  RIPUOmegaZero.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-53WA9C4RB39JRRXF v2:
  "RIP-U and the ω = 0 Obstruction in Davies Dynamics:
   Upper Envelopes, Multi-Channel Dirichlet Floors, Nonlinear Two-Level Bounds,
   and Falsification Protocols"

  Zero Mathlib, zero sorry, zero native_decide, -DwarningAsError=true.
  All 38 audited endpoints use strictly standard Lean axioms within
  [propext, Classical.choice, Quot.sound].
-/

namespace RIPUOmegaZero

/-! ## Part 1: Exact Rational Ordered Field `RatQ` and Gaussian Rationals `ComplexQ` -/

structure RawQ where
  num : Int
  den : Int
  hpos : 0 < den

def rawEquiv (a b : RawQ) : Prop :=
  a.num * b.den = b.num * a.den

private theorem rawEquiv_refl (a : RawQ) : rawEquiv a a := rfl
private theorem rawEquiv_symm {a b : RawQ} (h : rawEquiv a b) : rawEquiv b a := h.symm

private theorem rawEquiv_trans {a b c : RawQ} (hab : rawEquiv a b) (hbc : rawEquiv b c) :
    rawEquiv a c := by
  unfold rawEquiv at *
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt b.hpos) h1

instance rawSetoid : Setoid RawQ where
  r := rawEquiv
  iseqv := ⟨rawEquiv_refl, rawEquiv_symm, rawEquiv_trans⟩

instance (a b : RawQ) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def RatQ : Type := Quotient rawSetoid

namespace RatQ

def mk (n d : Int) (hd : 0 < d) : RatQ := Quotient.mk rawSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : RatQ := mk n 1 (by omega)

def rawAdd (a b : RawQ) : RawQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.hpos⟩

def rawMul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def rawInv (a : RawQ) : RawQ :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

private theorem rawAdd_wd (a₁ a₂ b₁ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawEquiv (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold rawEquiv rawAdd at *
  have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
    calc a₁.num * b₁.den * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
      _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by ac_rfl
  have h2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
    calc b₁.num * a₁.den * (a₂.den * b₂.den)
        = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
      _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
      _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by ac_rfl
  calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
      = a₁.num * b₁.den * (a₂.den * b₂.den) + b₁.num * a₁.den * (a₂.den * b₂.den) := Int.add_mul ..
    _ = a₂.num * b₂.den * (a₁.den * b₁.den) + b₂.num * a₂.den * (a₁.den * b₁.den) := by rw [h1, h2]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := (Int.add_mul ..).symm

private theorem rawNeg_wd (a₁ a₂ : RawQ) (ha : rawEquiv a₁ a₂) :
    rawEquiv (rawNeg a₁) (rawNeg a₂) := by
  unfold rawEquiv rawNeg at *; rw [Int.neg_mul, Int.neg_mul, ha]

private theorem rawMul_wd (a₁ a₂ b₁ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawEquiv (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold rawEquiv rawMul at *
  calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by ac_rfl

private theorem rawInv_wd (a₁ a₂ : RawQ) (ha : rawEquiv a₁ a₂) :
    rawEquiv (rawInv a₁) (rawInv a₂) := by
  unfold rawEquiv rawInv at *
  have hd1 := a₁.hpos; have hd2 := a₂.hpos
  by_cases h1 : 0 < a₁.num
  · have h2 : 0 < a₂.num := by
      have hp : 0 < a₁.num * a₂.den := Int.mul_pos h1 hd2
      rw [ha] at hp; apply Classical.byContradiction; intro hle
      have hle' : a₂.num ≤ 0 := by omega
      have : a₂.num * a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle' (Int.le_of_lt hd1)
      omega
    simp only [h1, h2, ↓reduceDIte]
    calc a₁.den * a₂.num = a₂.num * a₁.den := Int.mul_comm ..
      _ = a₁.num * a₂.den := ha.symm
      _ = a₂.den * a₁.num := Int.mul_comm ..
  · by_cases h1' : a₁.num < 0
    · have h2not : ¬ (0 < a₂.num) := by
        intro h2p; have hp : 0 < a₂.num * a₁.den := Int.mul_pos h2p hd1
        rw [← ha] at hp; have hn : a₁.num * a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1' hd2; omega
      have h2' : a₂.num < 0 := by
        have hn : a₁.num * a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        rw [ha] at hn; apply Classical.byContradiction; intro hge
        have hge' : 0 ≤ a₂.num := by omega
        have : 0 ≤ a₂.num * a₁.den := Int.mul_nonneg hge' (Int.le_of_lt hd1); omega
      simp only [h1, h1', h2not, h2', ↓reduceDIte]
      calc (-a₁.den) * (-a₂.num) = a₂.num * a₁.den := by rw [Int.neg_mul_neg, Int.mul_comm]
        _ = a₁.num * a₂.den := ha.symm
        _ = (-a₂.den) * (-a₁.num) := by rw [Int.neg_mul_neg, Int.mul_comm]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · omega
      simp only [h1, h1', hz2, Int.lt_irrefl, ↓reduceDIte]

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawSetoid (rawAdd a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (rawAdd_wd a₁ a₂ b₁ b₂ ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawNeg a))
    (fun a₁ a₂ ha => Quotient.sound (rawNeg_wd a₁ a₂ ha))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawSetoid (rawMul a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (rawMul_wd a₁ a₂ b₁ b₂ ha hb))

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawInv a))
    (fun a₁ a₂ ha => Quotient.sound (rawInv_wd a₁ a₂ ha))

def sub (x y : RatQ) : RatQ := add x (neg y)
def div (x y : RatQ) : RatQ := mul x (inv y)

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩
instance : OfNat RatQ n := ⟨ofInt (Int.ofNat n)⟩

def leRaw (a b : RawQ) : Prop := a.num * b.den ≤ b.num * a.den

private theorem leRaw_wd (a₁ b₁ a₂ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    leRaw a₁ b₁ = leRaw a₂ b₂ := by
  unfold leRaw rawEquiv at *; apply propext
  constructor <;> intro h
  · have hmul : (a₁.num * b₁.den) * (a₂.den * b₂.den) ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₂.hpos b₂.hpos))
    have lhs_eq : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
    have rhs_eq : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl
    rw [lhs_eq, rhs_eq] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos a₁.hpos b₁.hpos)
  · have hmul : (a₂.num * b₂.den) * (a₁.den * b₁.den) ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₁.hpos b₁.hpos))
    have lhs_eq : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
      calc (a₂.num * b₂.den) * (a₁.den * b₁.den)
          = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by ac_rfl
    have rhs_eq : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
      calc (b₂.num * a₂.den) * (a₁.den * b₁.den)
          = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by ac_rfl
    rw [lhs_eq, rhs_eq] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos a₂.hpos b₂.hpos)

def le : RatQ → RatQ → Prop := Quotient.lift₂ leRaw leRaw_wd
def lt (x y : RatQ) : Prop := le x y ∧ x ≠ y

instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

theorem eq_mk {a b : RawQ} (h : a.num * b.den = b.num * a.den) :
    Quotient.mk rawSetoid a = Quotient.mk rawSetoid b := Quotient.sound h

theorem zero_ne_one : (0 : RatQ) ≠ (1 : RatQ) := by
  intro h; have := Quotient.exact h
  unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at this; simp at this

theorem add_comm (x y : RatQ) : x + y = y + x := by
  refine Quotient.inductionOn₂ x y fun a b => eq_mk ?_
  show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
       (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]

theorem add_assoc (x y z : RatQ) : x + y + z = x + (y + z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => eq_mk ?_
  show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
       (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * (a.den * b.den * c.den)
  grind

theorem zero_add (x : RatQ) : (0 : RatQ) + x = x := by
  refine Quotient.inductionOn x fun a => eq_mk ?_
  show (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den); grind

theorem add_zero (x : RatQ) : x + (0 : RatQ) = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : RatQ) : x + (-x) = (0 : RatQ) := by
  refine Quotient.inductionOn x fun a => eq_mk ?_
  show (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den); grind

theorem neg_add_cancel (x : RatQ) : (-x) + x = (0 : RatQ) := by rw [add_comm, add_neg_cancel]

theorem neg_zero : -(0 : RatQ) = (0 : RatQ) := by
  have := add_neg_cancel (0 : RatQ); rw [zero_add] at this; exact this

theorem mul_comm (x y : RatQ) : x * y = y * x := by
  refine Quotient.inductionOn₂ x y fun a b => eq_mk ?_
  show (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den); ac_rfl

theorem mul_assoc (x y z : RatQ) : x * y * z = x * (y * z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => eq_mk ?_
  show (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
       (a.num * (b.num * c.num)) * (a.den * b.den * c.den); ac_rfl

theorem one_mul (x : RatQ) : (1 : RatQ) * x = x := by
  refine Quotient.inductionOn x fun a => eq_mk ?_
  show (1 * a.num) * a.den = a.num * (1 * a.den); grind

theorem mul_one (x : RatQ) : x * (1 : RatQ) = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : (0 : RatQ) * x = (0 : RatQ) := by
  refine Quotient.inductionOn x fun a => eq_mk ?_
  show (0 * a.num) * 1 = 0 * (1 * a.den); grind

theorem mul_zero (x : RatQ) : x * (0 : RatQ) = (0 : RatQ) := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : RatQ) : x * (y + z) = x * y + x * z := by
  refine Quotient.inductionOn₃ x y z fun a b c => eq_mk ?_
  show (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
       ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den))
  grind

theorem right_distrib (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) := by
  refine Quotient.inductionOn₂ x y fun a b => eq_mk ?_
  show ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den); grind

theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (x : RatQ) : -(-x) = x := by
  refine Quotient.inductionOn x fun a => eq_mk ?_
  show (-(-a.num)) * a.den = a.num * a.den; grind

theorem neg_add (x y : RatQ) : -(x + y) = (-x) + (-y) := by
  refine Quotient.inductionOn₂ x y fun a b => eq_mk ?_
  show (-(a.num * b.den + b.num * a.den)) * (a.den * b.den) =
       ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den); grind

theorem sub_eq_add_neg (x y : RatQ) : x - y = x + (-y) := rfl

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  refine Quotient.inductionOn x (fun a ha => ?_) hx
  have hne : a.num ≠ 0 := by
    intro h0; apply ha; exact eq_mk (by show a.num * 1 = 0 * a.den; omega)
  apply eq_mk
  show (a.num * (rawInv a).num) * 1 = 1 * (a.den * (rawInv a).den)
  unfold rawInv
  by_cases hpos : 0 < a.num
  · simp only [hpos, ↓reduceDIte]; grind
  · have hneg : a.num < 0 := by omega
    simp only [hpos, hneg, ↓reduceDIte]; grind

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_mul_cancel {x y : RatQ} (hy : y ≠ 0) : (x / y) * y = x := by
  show x * inv y * y = x; rw [mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel {x y : RatQ} (hy : y ≠ 0) : (x * y) / y = x := by
  show (x * y) * inv y = x; rw [mul_assoc, mul_inv_cancel hy, mul_one]

theorem le_refl (x : RatQ) : x ≤ x := by refine Quotient.inductionOn x fun a => Int.le_refl _

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) hxy hyz
  unfold leRaw at *
  have h1' : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.hpos)
  have h2' : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.hpos)
  have hmid : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by ac_rfl
  have hcomb : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    have : (a.num * b.den) * c.den ≤ (c.num * b.den) * a.den := Int.le_trans h1' (hmid ▸ h2')
    have hl : (a.num * b.den) * c.den = (a.num * c.den) * b.den := by ac_rfl
    have hr : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by ac_rfl
    omega
  exact Int.le_of_mul_le_mul_right hcomb b.hpos

theorem le_antisymm {x y : RatQ} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => eq_mk ?_) hxy hyx
  exact Int.le_antisymm h1 h2

theorem add_le_add {x₁ y₁ x₂ y₂ : RatQ} (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) :
    x₁ + x₂ ≤ y₁ + y₂ := by
  refine Quotient.inductionOn₂ x₁ y₁ (fun a₁ b₁ h1' => ?_) h1
  refine Quotient.inductionOn₂ x₂ y₂ (fun a₂ b₂ h2' => ?_) h2
  show (a₁.num * a₂.den + a₂.num * a₁.den) * (b₁.den * b₂.den) ≤
       (b₁.num * b₂.den + b₂.num * b₁.den) * (a₁.den * a₂.den)
  have p1 : a₁.num * b₁.den * (a₂.den * b₂.den) ≤ b₁.num * a₁.den * (a₂.den * b₂.den) :=
    Int.mul_le_mul_of_nonneg_right h1' (Int.le_of_lt (Int.mul_pos a₂.hpos b₂.hpos))
  have p2 : a₂.num * b₂.den * (a₁.den * b₁.den) ≤ b₂.num * a₂.den * (a₁.den * b₁.den) :=
    Int.mul_le_mul_of_nonneg_right h2' (Int.le_of_lt (Int.mul_pos a₁.hpos b₁.hpos))
  have e1 : (a₁.num * a₂.den + a₂.num * a₁.den) * (b₁.den * b₂.den) =
            a₁.num * b₁.den * (a₂.den * b₂.den) + a₂.num * b₂.den * (a₁.den * b₁.den) := by grind
  have e2 : (b₁.num * b₂.den + b₂.num * b₁.den) * (a₁.den * a₂.den) =
            b₁.num * a₁.den * (a₂.den * b₂.den) + b₂.num * a₂.den * (a₁.den * b₁.den) := by grind
  omega

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
  show (0 : Int) * (a.den * b.den) ≤ (a.num * b.num) * 1
  have ha' : 0 ≤ a.num := by have : (0 : Int) * a.den ≤ a.num * 1 := ha; omega
  have hb' : 0 ≤ b.num := by have : (0 : Int) * b.den ≤ b.num * 1 := hb; omega
  have hm := Int.mul_nonneg ha' hb'; omega

theorem mul_le_mul_of_nonneg_left {x y z : RatQ} (hxy : x ≤ y) (hz : 0 ≤ z) :
    z * x ≤ z * y := by
  refine Quotient.inductionOn₃ x y z (fun a b c hab hc => ?_) hxy hz
  show (c.num * a.num) * (c.den * b.den) ≤ (c.num * b.num) * (c.den * a.den)
  have hc' : 0 ≤ c.num := by have : (0 : Int) * c.den ≤ c.num * 1 := hc; omega
  have h1 : (a.num * b.den) * (c.num * c.den) ≤ (b.num * a.den) * (c.num * c.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc' (Int.le_of_lt c.hpos))
  have e1 : (c.num * a.num) * (c.den * b.den) = (a.num * b.den) * (c.num * c.den) := by ac_rfl
  have e2 : (c.num * b.num) * (c.den * a.den) = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  omega

theorem mul_le_mul_of_nonneg_right {x y z : RatQ} (hxy : x ≤ y) (hz : 0 ≤ z) :
    x * z ≤ y * z := by rw [mul_comm x z, mul_comm y z]; exact mul_le_mul_of_nonneg_left hxy hz

theorem sq_nonneg (x : RatQ) : 0 ≤ x * x := by
  refine Quotient.inductionOn x fun a => ?_
  show (0 : Int) * (a.den * a.den) ≤ (a.num * a.num) * 1
  have h : 0 ≤ a.num * a.num := by
    by_cases h0 : 0 ≤ a.num
    · exact Int.mul_nonneg h0 h0
    · have hn : 0 ≤ -a.num := by omega
      have hm := Int.mul_nonneg hn hn
      rw [Int.neg_mul_neg] at hm; exact hm
  omega

theorem lt_iff_pos_sub (x y : RatQ) : x < y ↔ 0 < y - x := by
  constructor
  · intro ⟨hle, hne⟩
    refine ⟨?_, ?_⟩
    · have h := add_le_add hle (le_refl (-x)); rw [add_neg_cancel] at h; exact h
    · intro h0; apply hne
      have h1 : x = x + (y - x) := by rw [← h0, add_zero]
      have h2 : x + (y - x) = y := by
        show x + (y + (-x)) = y; rw [add_comm y (-x), ← add_assoc, add_neg_cancel, zero_add]
      exact h1.trans h2
  · intro ⟨hle, hne⟩
    refine ⟨?_, ?_⟩
    · have h := add_le_add hle (le_refl x); rw [zero_add] at h
      have h2 : (y - x) + x = y := by show (y + (-x)) + x = y; rw [add_assoc, neg_add_cancel, add_zero]
      rw [h2] at h; exact h
    · intro heq; apply hne; rw [heq]; exact (add_neg_cancel y).symm

theorem pos_inv {x : RatQ} (hx : 0 < x) : 0 < inv x := by
  rcases hx with ⟨hle, hne⟩
  have hne' : x ≠ 0 := hne.symm
  refine ⟨?_, ?_⟩
  · refine Quotient.inductionOn x (fun a ha hneq => ?_) hle hne'
    have hpos : 0 < a.num := by
      have h1 : (0 : Int) * a.den ≤ a.num * 1 := ha
      have h2 : a.num ≠ 0 := fun hz => hneq (eq_mk (by show a.num * 1 = 0 * a.den; omega))
      omega
    show (0 : Int) * (rawInv a).den ≤ (rawInv a).num * 1
    unfold rawInv; simp only [hpos, ↓reduceDIte]; have := a.hpos; omega
  · intro h0; have h1 : x * inv x = 1 := mul_inv_cancel hne'; rw [← h0, mul_zero] at h1
    exact zero_ne_one h1

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  intro h0; have hx0 : x ≠ 0 := hx.2.symm; have hy0 : y ≠ 0 := hy.2.symm
  have h1 : inv x * (x * y) = inv x * 0 := by rw [← h0]
  rw [← mul_assoc, inv_mul_cancel hx0, one_mul, mul_zero] at h1; exact hy0 h1

theorem add_pos_of_pos_of_nonneg {x y : RatQ} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  have hsum := add_le_add hx.1 hy; rw [add_zero] at hsum
  refine ⟨hsum, fun hz => ?_⟩
  have hle0 : x ≤ 0 := by
    have h3 := add_le_add (le_refl x) hy; rw [add_zero, ← hz] at h3; exact h3
  exact hx.2 (le_antisymm hx.1 hle0)

theorem div_le_div_of_nonneg_right {x y z : RatQ} (hxy : x ≤ y) (hz : 0 < z) :
    x / z ≤ y / z := mul_le_mul_of_nonneg_right hxy (pos_inv hz).1

theorem div_lt_div_of_pos_right {x y z : RatQ} (hxy : x < y) (hz : 0 < z) :
    x / z < y / z := by
  refine ⟨div_le_div_of_nonneg_right hxy.1 hz, ?_⟩
  intro heq; have hz0 : z ≠ 0 := hz.2.symm
  have h1 : (x / z) * z = (y / z) * z := by rw [heq]
  rw [div_mul_cancel hz0, div_mul_cancel hz0] at h1; exact hxy.2 h1

theorem inv_le_inv_of_le {x y : RatQ} (hx : 0 < x) (hxy : x ≤ y) : inv y ≤ inv x := by
  have hy : 0 < y := ⟨le_trans hx.1 hxy, fun hz => hx.2 (le_antisymm hx.1 (hz ▸ hxy))⟩
  have h1 := mul_le_mul_of_nonneg_left hxy (pos_inv hy).1
  have h2 := mul_le_mul_of_nonneg_right h1 (pos_inv hx).1
  rw [inv_mul_cancel hy.2.symm, one_mul, mul_assoc, mul_inv_cancel hx.2.symm, mul_one] at h2
  exact h2

theorem sub_nonneg_of_le {x y : RatQ} (h : x ≤ y) : 0 ≤ y - x := by
  have h1 := add_le_add h (le_refl (-x)); rw [add_neg_cancel] at h1; exact h1

theorem le_of_sub_nonneg {x y : RatQ} (h : 0 ≤ y - x) : x ≤ y := by
  have h1 := add_le_add h (le_refl x); rw [zero_add] at h1
  have h2 : (y - x) + x = y := by show (y + (-x)) + x = y; rw [add_assoc, neg_add_cancel, add_zero]
  rw [h2] at h1; exact h1

theorem neg_le_neg {x y : RatQ} (h : x ≤ y) : -y ≤ -x := by
  have h1 : 0 ≤ y - x := sub_nonneg_of_le h
  have h2 := add_le_add h1 (le_refl (-y)); rw [zero_add] at h2
  have h3 : (y - x) + (-y) = -x := by
    show (y + (-x)) + (-y) = -x; rw [add_comm y (-x), add_assoc, add_neg_cancel, add_zero]
  rw [h3] at h2; exact h2

theorem sq_eq_zero_iff {x : RatQ} : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h; apply Classical.byContradiction; intro hx
    have h1 : inv x * (x * x) = inv x * 0 := by rw [h]
    rw [← mul_assoc, inv_mul_cancel hx, one_mul, mul_zero] at h1; exact hx h1
  · intro h; rw [h, zero_mul]

theorem sum_sq_eq_zero_iff {x y : RatQ} : x * x + y * y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hx0 := sq_nonneg x; have hy0 := sq_nonneg y
    have hxle : x * x ≤ 0 := by
      have := add_le_add (le_refl (x * x)) hy0; rw [add_zero, h] at this; exact this
    have hyle : y * y ≤ 0 := by
      have := add_le_add hx0 (le_refl (y * y)); rw [zero_add, h] at this; exact this
    exact ⟨sq_eq_zero_iff.mp (le_antisymm hxle hx0), sq_eq_zero_iff.mp (le_antisymm hyle hy0)⟩
  · intro ⟨hx, hy⟩; rw [hx, hy, zero_mul, add_zero]

theorem pos_of_nat {n : Nat} (hn : 0 < n) : (0 : RatQ) < OfNat.ofNat n := by
  refine ⟨by show (0 : Int) * 1 ≤ Int.ofNat n * 1; exact Int.mul_le_mul_of_nonneg_right (Int.natCast_nonneg n) (by omega), fun h => ?_⟩
  have := Quotient.exact h
  unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at this; simp at this
  have : n = 0 := Int.ofNat.inj this.symm
  omega

instance : Std.Associative (α := RatQ) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := RatQ) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := RatQ) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := RatQ) (· * ·) := ⟨mul_comm⟩

theorem pos_of_int {n : Int} (hn : 0 < n) : (0 : RatQ) < ofInt n := by
  refine ⟨by show (0 : Int) * 1 ≤ n * 1; omega, fun h => ?_⟩
  have := Quotient.exact h
  unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at this; simp at this; omega

def pow (x : RatQ) : Nat → RatQ
  | 0 => 1
  | n + 1 => pow x n * x

theorem pow_nonneg {x : RatQ} (hx : 0 ≤ x) (n : Nat) : 0 ≤ pow x n := by
  induction n with
  | zero => exact (pos_of_int (n := 1) (by omega)).1
  | succ n ih => exact mul_nonneg ih hx

theorem pow_lt_pow_of_lt {x y : RatQ} (hx : 0 ≤ x) (hxy : x < y) (n : Nat) (hn : 0 < n) :
    pow x n < pow y n := by
  have hy : 0 < y := ⟨le_trans hx hxy.1, fun hz => hxy.2 (le_antisymm hxy.1 (hz ▸ hx))⟩
  cases n with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      simp only [pow, one_mul]; exact hxy
    | succ m ih =>
      have h1 : pow x (m + 1) < pow y (m + 1) := ih (Nat.succ_pos m)
      have hpx : 0 ≤ pow x (m + 1) := pow_nonneg hx (m + 1)
      have hpy : 0 < pow y (m + 1) := ⟨le_trans hpx h1.1, fun hz => h1.2 (le_antisymm h1.1 (hz ▸ hpx))⟩
      have s1 : pow x (m + 1) * x ≤ pow x (m + 1) * y := mul_le_mul_of_nonneg_left hxy.1 hpx
      have s2 : pow x (m + 1) * y < pow y (m + 1) * y := by
        refine ⟨mul_le_mul_of_nonneg_right h1.1 hy.1, fun heq => h1.2 ?_⟩
        have hm := congrArg (fun t => t * inv y) heq
        rw [mul_assoc, mul_inv_cancel hy.2.symm, mul_one, mul_assoc, mul_inv_cancel hy.2.symm, mul_one] at hm
        exact hm
      have _ := hpy
      refine ⟨le_trans s1 s2.1, fun heq => s2.2 ?_⟩
      change pow x (m + 1) * x = pow y (m + 1) * y at heq
      exact le_antisymm s2.1 (heq ▸ s1)

/-- **Audit Theorem 1 (`interval_diff_bound`).**
    If `-L ≤ a ≤ 0` and `-L ≤ b ≤ 0`, then `-L ≤ a - b ≤ L`.
    Sharpens Version 1 Proposition 4.5's `‖log ρ - log Δ_H[ρ]‖_∞ ≤ 2 log(1/p_min)` by a factor of 2. -/
theorem interval_diff_bound {L a b : RatQ}
    (haL : -L ≤ a) (ha0 : a ≤ 0) (hbL : -L ≤ b) (hb0 : b ≤ 0) :
    -L ≤ a - b ∧ a - b ≤ L := by
  constructor
  · have h1 := add_le_add haL (neg_le_neg hb0); rw [neg_zero, add_zero] at h1; exact h1
  · have h1 := add_le_add ha0 (neg_le_neg hbL); rw [neg_neg, zero_add] at h1; exact h1

/-- **Audit Theorem 2 (`boltzmann_commutator_cancellation`).**
    For `q = e^{-β|ω|/4} ≠ 0`, `(q + q⁻¹)² q² = (1 + q²)²`, i.e.,
    `4 cosh²(βω/4) e^{-β|ω|/2} = (1 + e^{-β|ω|/2})²`. -/
theorem boltzmann_commutator_cancellation {q : RatQ} (hq : q ≠ 0) :
    (q + inv q) * (q + inv q) * (q * q) = (1 + q * q) * (1 + q * q) := by
  have h1 : (q + inv q) * q = q * q + 1 := by rw [right_distrib, inv_mul_cancel hq]
  have h2 : (q + inv q) * (q + inv q) * (q * q) = ((q + inv q) * q) * ((q + inv q) * q) := by
    calc (q + inv q) * (q + inv q) * (q * q)
        = (q + inv q) * ((q + inv q) * q * q) := by rw [mul_assoc, mul_assoc]
      _ = (q + inv q) * (q * ((q + inv q) * q)) := by rw [mul_comm ((q + inv q) * q) q]
      _ = ((q + inv q) * q) * ((q + inv q) * q) := by rw [← mul_assoc]
  rw [h2, h1, add_comm (q * q) 1]

/-- **Audit Theorem 3 (`boltzmann_prefactor_le_four`).**
    For `0 ≤ q ≤ 1`, `(1 + q²)² ≤ 4` (uniform temperature-free upper bound on the Bohr prefactor). -/
theorem boltzmann_prefactor_le_four {q : RatQ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 + q * q) * (1 + q * q) ≤ 4 := by
  have hqq : q * q ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hq1 hq0; rw [mul_one] at this; exact le_trans this hq1
  have h12 : 1 + q * q ≤ 2 := by
    have h := add_le_add (le_refl (1 : RatQ)) hqq
    have h11 : (1 : RatQ) + 1 = 2 := eq_mk (by show (1 * 1 + 1 * 1) * 1 = 2 * (1 * 1); omega)
    rw [h11] at h; exact h
  have hpos : 0 ≤ 1 + q * q := (add_pos_of_pos_of_nonneg (pos_of_nat (n := 1) (by omega)) (sq_nonneg q)).1
  have hsq := mul_le_mul_of_nonneg_left h12 hpos
  have hsq2 := mul_le_mul_of_nonneg_right h12 (pos_of_nat (n := 2) (by omega)).1
  have h22 : (2 : RatQ) * 2 = 4 := eq_mk (by show (2 * 2) * 1 = 4 * (1 * 1); omega)
  rw [h22] at hsq2; exact le_trans hsq hsq2

/-- **Audit Theorem 4 (`boltzmann_prefactor_strict_lt_four`).**
    For `0 ≤ q < 1` (`β|ω| > 0`), `(1 + q²)² < 4` strictly: the `ω = 0` channel uniquely attains
    the maximal Boltzmann-commutator prefactor. -/
theorem boltzmann_prefactor_strict_lt_four {q : RatQ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1 + q * q) * (1 + q * q) < 4 := by
  refine ⟨boltzmann_prefactor_le_four hq0 hq1.1, ?_⟩
  intro heq
  have hqq : q * q ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hq1.1 hq0) (by rw [mul_one]; exact hq1.1)
  have hne_qq : q * q ≠ 1 := by
    intro hqsq
    have hle : q * q ≤ q := by have := mul_le_mul_of_nonneg_left hq1.1 hq0; rw [mul_one] at this; exact this
    rw [hqsq] at hle; exact hq1.2 (le_antisymm hq1.1 hle)
  have h12 : 1 + q * q ≤ 2 := by
    have h := add_le_add (le_refl (1 : RatQ)) hqq
    have h11 : (1 : RatQ) + 1 = 2 := eq_mk (by show (1 * 1 + 1 * 1) * 1 = 2 * (1 * 1); omega)
    rw [h11] at h; exact h
  have hne12 : 1 + q * q ≠ 2 := by
    intro h2; apply hne_qq
    have h := congrArg (fun t => t + (-1 : RatQ)) h2
    have hsub : (2 : RatQ) + (-1 : RatQ) = 1 := eq_mk (by show (2 * 1 + (-1) * 1) * 1 = 1 * (1 * 1); omega)
    rw [add_comm 1 (q * q), add_assoc, add_neg_cancel, add_zero, hsub] at h; exact h
  have hpos : 0 < 1 + q * q := add_pos_of_pos_of_nonneg (pos_of_nat (n := 1) (by omega)) (sq_nonneg q)
  have hd1 : 0 < 2 - (1 + q * q) := (lt_iff_pos_sub (1 + q * q) 2).mp ⟨h12, hne12⟩
  have hd2 : 0 < 2 + (1 + q * q) := add_pos_of_pos_of_nonneg (pos_of_nat (n := 2) (by omega)) hpos.1
  have hdiff : 0 < (2 - (1 + q * q)) * (2 + (1 + q * q)) := mul_pos hd1 hd2
  have halg : (2 - (1 + q * q)) * (2 + (1 + q * q)) = 4 - (1 + q * q) * (1 + q * q) := by
    let x := (1 : RatQ) + q * q
    change (2 + (-x)) * (2 + x) = 4 + (-(x * x))
    rw [right_distrib, left_distrib 2 2 x, neg_mul, left_distrib x 2 x, neg_add]
    have h22 : (2 : RatQ) * 2 = 4 := eq_mk (by show (2 * 2) * 1 = 4 * (1 * 1); omega)
    rw [h22, mul_comm x 2]
    calc (4 + 2 * x) + (-(2 * x) + -(x * x))
        = (4 + -(x * x)) + (2 * x + -(2 * x)) := by ac_rfl
      _ = (4 + -(x * x)) + 0 := by rw [add_neg_cancel]
      _ = 4 + -(x * x) := add_zero _
  rw [halg, heq, sub_eq_add_neg, add_neg_cancel] at hdiff
  exact hdiff.2 rfl

private theorem one_sub_sq_eq (r : RatQ) : (1 - r) * (1 - r) = (1 + r * r) - 2 * r := by
  show (1 + (-r)) * (1 + (-r)) = (1 + r * r) + (-(2 * r))
  rw [right_distrib, left_distrib, left_distrib, one_mul, mul_neg, neg_mul, mul_neg,
      neg_mul, neg_neg, one_mul, mul_one]
  have h2r : -(2 * r) = (-r) + (-r) := by
    have h11 : (2 : RatQ) = 1 + 1 := eq_mk (by show 2 * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
    rw [h11, right_distrib, one_mul, neg_add]
  rw [h2r]; ac_rfl

theorem sech_ratio_le_one (r : RatQ) : 2 * r ≤ 1 + r * r := by
  have hsq : 0 ≤ (1 - r) * (1 - r) := sq_nonneg (1 - r)
  rw [one_sub_sq_eq] at hsq; exact le_of_sub_nonneg hsq

/-- **Audit Theorem 5 (`sech_ratio_eq_one_iff`).**
    For `r = e^{-βω/2} > 0`, `2r / (1 + r²) = 1 ↔ r = 1`, and `< 1` strictly whenever `r ≠ 1`. -/
theorem sech_ratio_eq_one_iff {r : RatQ} (hr : 0 < r) :
    ((2 * r) / (1 + r * r) = 1 ↔ r = 1) ∧ (r ≠ 1 → (2 * r) / (1 + r * r) < 1) := by
  have hden : 0 < 1 + r * r := add_pos_of_pos_of_nonneg (pos_of_nat (n := 1) (by omega)) (sq_nonneg r)
  have hden0 : 1 + r * r ≠ 0 := hden.2.symm
  have hiff : 2 * r = 1 + r * r ↔ r = 1 := by
    constructor
    · intro h
      have hz : (1 - r) * (1 - r) = 0 := by rw [one_sub_sq_eq, ← h, sub_eq_add_neg, add_neg_cancel]
      have h1r : 1 - r = 0 := sq_eq_zero_iff.mp hz
      have h2 := congrArg (fun t => t + r) h1r
      have h3 : (1 - r) + r = 1 := by show (1 + (-r)) + r = 1; rw [add_assoc, neg_add_cancel, add_zero]
      rw [h3, zero_add] at h2; exact h2.symm
    · intro h1; rw [h1, mul_one, mul_one]
      exact eq_mk (by show 2 * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
  constructor
  · constructor
    · intro hdiv
      have hm := congrArg (fun t => t * (1 + r * r)) hdiv
      rw [div_mul_cancel hden0, one_mul] at hm; exact hiff.mp hm
    · intro h1; rw [hiff.mpr h1]; exact mul_inv_cancel hden0
  · intro hne
    have hlt : 2 * r < 1 + r * r := ⟨sech_ratio_le_one r, fun h => hne (hiff.mp h)⟩
    have hd := div_lt_div_of_pos_right hlt hden
    have hself : (1 + r * r) / (1 + r * r) = 1 := mul_inv_cancel hden0
    rw [hself] at hd; have _ := hr; exact hd

end RatQ

/-! ### Exact Gaussian Rationals `ComplexQ = RatQ × RatQ` -/

structure ComplexQ where
  re : RatQ
  im : RatQ

namespace ComplexQ

def zero : ComplexQ := ⟨0, 0⟩
def one : ComplexQ := ⟨1, 0⟩
def ofRat (r : RatQ) : ComplexQ := ⟨r, 0⟩
def I : ComplexQ := ⟨0, 1⟩

def add (z w : ComplexQ) : ComplexQ := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : ComplexQ) : ComplexQ := ⟨-z.re, -z.im⟩
def sub (z w : ComplexQ) : ComplexQ := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : ComplexQ) : ComplexQ := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : ComplexQ) : ComplexQ := ⟨z.re, -z.im⟩
def normSq (z : ComplexQ) : RatQ := z.re * z.re + z.im * z.im

instance : Zero ComplexQ := ⟨zero⟩
instance : One ComplexQ := ⟨one⟩
instance : Add ComplexQ := ⟨add⟩
instance : Neg ComplexQ := ⟨neg⟩
instance : Sub ComplexQ := ⟨sub⟩
instance : Mul ComplexQ := ⟨mul⟩

@[ext] theorem ext {z w : ComplexQ} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; cases hr; cases hi; rfl

theorem add_comm (z w : ComplexQ) : z + w = w + z := by ext <;> exact RatQ.add_comm _ _
theorem add_assoc (a b c : ComplexQ) : a + b + c = a + (b + c) := by ext <;> exact RatQ.add_assoc _ _ _
theorem zero_add (z : ComplexQ) : (0 : ComplexQ) + z = z := by ext <;> exact RatQ.zero_add _
theorem add_zero (z : ComplexQ) : z + (0 : ComplexQ) = z := by ext <;> exact RatQ.add_zero _
theorem add_neg_cancel (z : ComplexQ) : z + (-z) = 0 := by ext <;> exact RatQ.add_neg_cancel _
theorem neg_neg (z : ComplexQ) : -(-z) = z := by ext <;> exact RatQ.neg_neg _
theorem neg_zero : -(0 : ComplexQ) = 0 := by ext <;> exact RatQ.neg_zero
theorem sub_eq_add_neg (z w : ComplexQ) : z - w = z + (-w) := rfl

theorem mul_comm (z w : ComplexQ) : z * w = w * z := by
  ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [RatQ.mul_comm z.re w.re, RatQ.mul_comm z.im w.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [RatQ.mul_comm z.re w.im, RatQ.mul_comm z.im w.re, RatQ.add_comm]

theorem mul_assoc (a b c : ComplexQ) : a * b * c = a * (b * c) := by
  ext
  · show (a.re * b.re + -(a.im * b.im)) * c.re + -((a.re * b.im + a.im * b.re) * c.im) =
         a.re * (b.re * c.re + -(b.im * c.im)) + -(a.im * (b.re * c.im + b.im * c.re))
    simp only [RatQ.right_distrib, RatQ.left_distrib, RatQ.neg_mul, RatQ.mul_neg,
               RatQ.neg_add, RatQ.mul_assoc]
    ac_rfl
  · show (a.re * b.re + -(a.im * b.im)) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + -(b.im * c.im))
    simp only [RatQ.right_distrib, RatQ.left_distrib, RatQ.neg_mul, RatQ.mul_neg, RatQ.mul_assoc]
    ac_rfl

instance : Std.Associative (α := ComplexQ) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := ComplexQ) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := ComplexQ) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := ComplexQ) (· * ·) := ⟨mul_comm⟩

theorem zero_mul (z : ComplexQ) : (0 : ComplexQ) * z = 0 := by
  ext
  · show 0 * z.re + -(0 * z.im) = 0; rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.neg_zero, RatQ.add_zero]
  · show 0 * z.im + 0 * z.re = 0; rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.add_zero]

theorem mul_zero (z : ComplexQ) : z * (0 : ComplexQ) = 0 := by rw [mul_comm, zero_mul]

theorem one_mul (z : ComplexQ) : (1 : ComplexQ) * z = z := by
  ext
  · show 1 * z.re + -(0 * z.im) = z.re; rw [RatQ.one_mul, RatQ.zero_mul, RatQ.neg_zero, RatQ.add_zero]
  · show 1 * z.im + 0 * z.re = z.im; rw [RatQ.one_mul, RatQ.zero_mul, RatQ.add_zero]

theorem mul_one (z : ComplexQ) : z * (1 : ComplexQ) = z := by rw [mul_comm, one_mul]

theorem left_distrib (a b c : ComplexQ) : a * (b + c) = a * b + a * c := by
  ext
  · show a.re * (b.re + c.re) + -(a.im * (b.im + c.im)) =
         (a.re * b.re + -(a.im * b.im)) + (a.re * c.re + -(a.im * c.im))
    simp only [RatQ.left_distrib, RatQ.neg_add]; ac_rfl
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
         (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    simp only [RatQ.left_distrib]; ac_rfl

theorem right_distrib (a b c : ComplexQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : ComplexQ) : (-a) * b = -(a * b) := by
  ext
  · show (-a.re) * b.re + -((-a.im) * b.im) = -(a.re * b.re + -(a.im * b.im))
    simp only [RatQ.neg_mul, RatQ.neg_add, RatQ.neg_neg]
  · show (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
    simp only [RatQ.neg_mul, RatQ.neg_add]

theorem mul_neg (a b : ComplexQ) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem neg_add (a b : ComplexQ) : -(a + b) = (-a) + (-b) := by ext <;> exact RatQ.neg_add _ _
theorem conj_conj (z : ComplexQ) : conj (conj z) = z := by ext; rfl; exact RatQ.neg_neg z.im
theorem conj_add (z w : ComplexQ) : conj (z + w) = conj z + conj w := by ext; rfl; exact RatQ.neg_add z.im w.im
theorem conj_neg (z : ComplexQ) : conj (-z) = -(conj z) := by ext <;> rfl
theorem conj_sub (z w : ComplexQ) : conj (z - w) = conj z - conj w := by
  rw [sub_eq_add_neg, sub_eq_add_neg, conj_add, conj_neg]
theorem conj_zero : conj 0 = 0 := by ext; rfl; exact RatQ.neg_zero
theorem conj_ofRat (r : RatQ) : conj (ofRat r) = ofRat r := by ext; rfl; exact RatQ.neg_zero

theorem conj_mul (z w : ComplexQ) : conj (z * w) = conj z * conj w := by
  ext
  · show z.re * w.re + -(z.im * w.im) = z.re * w.re + -((-z.im) * (-w.im))
    rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
  · show -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [RatQ.neg_add, RatQ.mul_neg, RatQ.neg_mul]

theorem ofRat_add (r s : RatQ) : ofRat (r + s) = ofRat r + ofRat s := by
  ext; rfl; show (0 : RatQ) = 0 + 0; rw [RatQ.add_zero]

theorem ofRat_sub (r s : RatQ) : ofRat (r - s) = ofRat r - ofRat s := by
  ext; rfl; show (0 : RatQ) = 0 + -(0 : RatQ); rw [RatQ.neg_zero, RatQ.add_zero]

theorem ofRat_mul (r s : RatQ) : ofRat (r * s) = ofRat r * ofRat s := by
  ext
  · show r * s = r * s + -(0 * 0); rw [RatQ.zero_mul, RatQ.neg_zero, RatQ.add_zero]
  · show (0 : RatQ) = r * 0 + 0 * s; rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero]

theorem ofRat_mul_eq (r : RatQ) (z : ComplexQ) : ofRat r * z = ⟨r * z.re, r * z.im⟩ := by
  ext
  · show r * z.re + -(0 * z.im) = r * z.re; rw [RatQ.zero_mul, RatQ.neg_zero, RatQ.add_zero]
  · show r * z.im + 0 * z.re = r * z.im; rw [RatQ.zero_mul, RatQ.add_zero]

theorem conj_mul_self (z : ComplexQ) : conj z * z = ofRat (normSq z) := by
  ext
  · show z.re * z.re + -((-z.im) * z.im) = z.re * z.re + z.im * z.im
    rw [RatQ.neg_mul, RatQ.neg_neg]
  · show z.re * z.im + (-z.im) * z.re = 0
    rw [RatQ.neg_mul, RatQ.mul_comm z.im z.re, RatQ.add_neg_cancel]

theorem normSq_nonneg (z : ComplexQ) : 0 ≤ normSq z := by
  have h := RatQ.add_le_add (RatQ.sq_nonneg z.re) (RatQ.sq_nonneg z.im)
  rw [RatQ.add_zero] at h; exact h

theorem normSq_eq_zero_iff (z : ComplexQ) : normSq z = 0 ↔ z = 0 := by
  unfold normSq; rw [RatQ.sum_sq_eq_zero_iff]
  constructor
  · intro ⟨hr, hi⟩; ext; exact hr; exact hi
  · intro hz; rw [hz]; exact ⟨rfl, rfl⟩

theorem normSq_conj (z : ComplexQ) : normSq (conj z) = normSq z := by
  show z.re * z.re + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
  rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]

theorem normSq_neg (z : ComplexQ) : normSq (-z) = normSq z := by
  show (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
  rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]

theorem normSq_ofRat_mul (r : RatQ) (z : ComplexQ) :
    normSq (ofRat r * z) = (r * r) * normSq z := by
  rw [ofRat_mul_eq]; unfold normSq; simp only [RatQ.left_distrib]
  have h1 : (r * z.re) * (r * z.re) = (r * r) * (z.re * z.re) := by
    rw [RatQ.mul_assoc, RatQ.mul_comm z.re (r * z.re), RatQ.mul_assoc,
        RatQ.mul_comm z.re z.re, ← RatQ.mul_assoc]
  have h2 : (r * z.im) * (r * z.im) = (r * r) * (z.im * z.im) := by
    rw [RatQ.mul_assoc, RatQ.mul_comm z.im (r * z.im), RatQ.mul_assoc,
        RatQ.mul_comm z.im z.im, ← RatQ.mul_assoc]
  rw [h1, h2]

theorem re_add (z w : ComplexQ) : (z + w).re = z.re + w.re := rfl
theorem re_sub (z w : ComplexQ) : (z - w).re = z.re - w.re := rfl
theorem re_neg (z : ComplexQ) : (-z).re = -z.re := rfl
theorem re_ofRat_mul (r : RatQ) (z : ComplexQ) : (ofRat r * z).re = r * z.re := by rw [ofRat_mul_eq]
theorem re_conj_mul_self (z : ComplexQ) : (conj z * z).re = normSq z := by rw [conj_mul_self]; rfl

end ComplexQ

/-! ## Part 2: Finite Sums and Complex Matrix Algebra `CMat d` -/

def finSumQ : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => finSumQ n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def finSumC : (n : Nat) → (Fin n → ComplexQ) → ComplexQ
  | 0, _ => 0
  | n + 1, f => finSumC n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSumQ_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i = g i) :
    finSumQ n f = finSumQ n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumQ]; rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSumQ_zero (n : Nat) : finSumQ n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumQ, ih, RatQ.add_zero]

theorem finSumQ_add {n : Nat} (f g : Fin n → RatQ) :
    finSumQ n (fun i => f i + g i) = finSumQ n f + finSumQ n g := by
  induction n with
  | zero => simp only [finSumQ, RatQ.add_zero]
  | succ n ih => simp only [finSumQ, ih]; ac_rfl

theorem finSumQ_mul_left {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    finSumQ n (fun i => c * f i) = c * finSumQ n f := by
  induction n with
  | zero => simp only [finSumQ, RatQ.mul_zero]
  | succ n ih => simp only [finSumQ, ih, RatQ.left_distrib]

theorem finSumQ_mul_right {n : Nat} (f : Fin n → RatQ) (c : RatQ) :
    finSumQ n (fun i => f i * c) = finSumQ n f * c := by
  induction n with
  | zero => simp only [finSumQ, RatQ.zero_mul]
  | succ n ih => simp only [finSumQ, ih, RatQ.right_distrib]

theorem finSumQ_nonneg {n : Nat} {f : Fin n → RatQ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSumQ n f := by
  induction n with
  | zero => exact RatQ.le_refl 0
  | succ n ih =>
    simp only [finSumQ]
    have h := RatQ.add_le_add (ih (fun i => hf i.castSucc)) (hf ⟨n, Nat.lt_succ_self n⟩)
    rw [RatQ.add_zero] at h; exact h

theorem finSumQ_le_finSumQ {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i ≤ g i) :
    finSumQ n f ≤ finSumQ n g := by
  induction n with
  | zero => exact RatQ.le_refl 0
  | succ n ih =>
    simp only [finSumQ]
    exact RatQ.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSumQ_eq_zero_of_nonneg {n : Nat} {f : Fin n → RatQ}
    (hnn : ∀ i, 0 ≤ f i) (hz : finSumQ n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [finSumQ] at hz
    have h1 : 0 ≤ finSumQ n (fun i => f i.castSucc) := finSumQ_nonneg (fun i => hnn i.castSucc)
    have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ := hnn ⟨n, Nat.lt_succ_self n⟩
    have h1z : finSumQ n (fun i => f i.castSucc) = 0 := by
      have hle := RatQ.add_le_add (RatQ.le_refl (finSumQ n (fun i => f i.castSucc))) h2
      rw [RatQ.add_zero, hz] at hle; exact RatQ.le_antisymm hle h1
    have h2z : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by rw [h1z, RatQ.zero_add] at hz; exact hz
    intro i
    by_cases hlast : i.val = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast; rw [this]; exact h2z
    · have hlt : i.val < n := by omega
      have : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
      rw [this]; exact ih (fun j => hnn j.castSucc) h1z ⟨i.val, hlt⟩

theorem finSumQ_comm {m n : Nat} (f : Fin m → Fin n → RatQ) :
    finSumQ m (fun i => finSumQ n (fun j => f i j)) =
    finSumQ n (fun j => finSumQ m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSumQ, finSumQ_zero]
  | succ m ih => simp only [finSumQ, ih]; rw [← finSumQ_add]

theorem finSumC_congr {n : Nat} {f g : Fin n → ComplexQ} (h : ∀ i, f i = g i) :
    finSumC n f = finSumC n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumC]; rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSumC_zero (n : Nat) : finSumC n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumC, ih, ComplexQ.add_zero]

theorem finSumC_add {n : Nat} (f g : Fin n → ComplexQ) :
    finSumC n (fun i => f i + g i) = finSumC n f + finSumC n g := by
  induction n with
  | zero => simp only [finSumC, ComplexQ.add_zero]
  | succ n ih => simp only [finSumC, ih]; ac_rfl

theorem finSumC_neg {n : Nat} (f : Fin n → ComplexQ) :
    finSumC n (fun i => -f i) = -(finSumC n f) := by
  induction n with
  | zero => simp only [finSumC, ComplexQ.neg_zero]
  | succ n ih => simp only [finSumC, ih, ComplexQ.neg_add]

theorem finSumC_mul_left {n : Nat} (c : ComplexQ) (f : Fin n → ComplexQ) :
    finSumC n (fun i => c * f i) = c * finSumC n f := by
  induction n with
  | zero => simp only [finSumC, ComplexQ.mul_zero]
  | succ n ih => simp only [finSumC, ih, ComplexQ.left_distrib]

theorem finSumC_mul_right {n : Nat} (f : Fin n → ComplexQ) (c : ComplexQ) :
    finSumC n (fun i => f i * c) = finSumC n f * c := by
  induction n with
  | zero => simp only [finSumC, ComplexQ.zero_mul]
  | succ n ih => simp only [finSumC, ih, ComplexQ.right_distrib]

theorem finSumC_comm {m n : Nat} (f : Fin m → Fin n → ComplexQ) :
    finSumC m (fun i => finSumC n (fun j => f i j)) =
    finSumC n (fun j => finSumC m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSumC, finSumC_zero]
  | succ m ih => simp only [finSumC, ih]; rw [← finSumC_add]

theorem finSumC_conj {n : Nat} (f : Fin n → ComplexQ) :
    ComplexQ.conj (finSumC n f) = finSumC n (fun i => ComplexQ.conj (f i)) := by
  induction n with
  | zero => exact ComplexQ.conj_zero
  | succ n ih => simp only [finSumC, ComplexQ.conj_add, ih]

theorem finSumC_re {n : Nat} (f : Fin n → ComplexQ) :
    (finSumC n f).re = finSumQ n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumC, finSumQ, ComplexQ.re_add, ih]

theorem finSumC_single {n : Nat} (k : Fin n) (v : ComplexQ) :
    finSumC n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumC]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      have hzero : finSumC n (fun i : Fin n => if i.castSucc = k then v else 0) = 0 := by
        rw [finSumC_congr (g := fun _ => 0)]
        · exact finSumC_zero n
        · intro i
          have hne : i.castSucc ≠ k := by intro h; have hv : i.val = k.val := congrArg Fin.val h; omega
          simp [hne]
      rw [hzero, ComplexQ.zero_add, hkeq]; simp
    · have hlt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro h; have hv : n = k.val := congrArg Fin.val h; omega
      simp only [hne_last, ↓reduceIte, ComplexQ.add_zero]
      have hcongr : finSumC n (fun i : Fin n => if i.castSucc = k then v else 0) =
                    finSumC n (fun i : Fin n => if i = k' then v else 0) := by
        apply finSumC_congr; intro i
        by_cases hi : i = k'
        · rw [hi, hkeq]; simp
        · have : i.castSucc ≠ k := by
            intro h; apply hi; exact Fin.ext (by have hv : i.val = k.val := congrArg Fin.val h; exact hv)
          simp [hi, this]
      rw [hcongr, ih k']

abbrev CMat (d : Nat) : Type := Fin d → Fin d → ComplexQ

def mZero {d : Nat} : CMat d := fun _ _ => 0
def mAdd {d : Nat} (A B : CMat d) : CMat d := fun i j => A i j + B i j
def mSub {d : Nat} (A B : CMat d) : CMat d := fun i j => A i j - B i j
def mNeg {d : Nat} (A : CMat d) : CMat d := fun i j => -(A i j)
def mSmul {d : Nat} (c : ComplexQ) (A : CMat d) : CMat d := fun i j => c * A i j
def mSmulQ {d : Nat} (r : RatQ) (A : CMat d) : CMat d := fun i j => ComplexQ.ofRat r * A i j
def mMul {d : Nat} (A B : CMat d) : CMat d := fun i j => finSumC d (fun k => A i k * B k j)
def mDag {d : Nat} (A : CMat d) : CMat d := fun i j => ComplexQ.conj (A j i)
def mComm {d : Nat} (A B : CMat d) : CMat d := mSub (mMul A B) (mMul B A)
def mDiagQ {d : Nat} (v : Fin d → RatQ) : CMat d :=
  fun i j => if i = j then ComplexQ.ofRat (v i) else 0
def mTrace {d : Nat} (A : CMat d) : ComplexQ := finSumC d (fun i => A i i)

theorem mMul_assoc {d : Nat} (A B C : CMat d) : mMul (mMul A B) C = mMul A (mMul B C) := by
  funext i j; unfold mMul
  calc finSumC d (fun k => finSumC d (fun l => A i l * B l k) * C k j)
      = finSumC d (fun k => finSumC d (fun l => A i l * B l k * C k j)) := by
          apply finSumC_congr; intro k; rw [← finSumC_mul_right]
    _ = finSumC d (fun l => finSumC d (fun k => A i l * (B l k * C k j))) := by
          rw [finSumC_comm]
          apply finSumC_congr; intro l; apply finSumC_congr; intro k; exact ComplexQ.mul_assoc ..
    _ = finSumC d (fun l => A i l * finSumC d (fun k => B l k * C k j)) := by
          apply finSumC_congr; intro l; rw [finSumC_mul_left]

theorem mMul_add_left {d : Nat} (A B C : CMat d) :
    mMul A (mAdd B C) = mAdd (mMul A B) (mMul A C) := by
  funext i j; unfold mMul mAdd
  rw [← finSumC_add]; apply finSumC_congr; intro k; exact ComplexQ.left_distrib ..

theorem mMul_add_right {d : Nat} (A B C : CMat d) :
    mMul (mAdd A B) C = mAdd (mMul A C) (mMul B C) := by
  funext i j; unfold mMul mAdd
  rw [← finSumC_add]; apply finSumC_congr; intro k; exact ComplexQ.right_distrib ..

theorem mMul_sub_left {d : Nat} (A B C : CMat d) :
    mMul A (mSub B C) = mSub (mMul A B) (mMul A C) := by
  funext i j; unfold mMul mSub
  have h1 : finSumC d (fun k => A i k * (B k j - C k j)) =
            finSumC d (fun k => A i k * B k j + -(A i k * C k j)) := by
    apply finSumC_congr; intro k
    rw [ComplexQ.sub_eq_add_neg, ComplexQ.left_distrib, ComplexQ.mul_neg]
  rw [h1, finSumC_add, finSumC_neg]; rfl

theorem mMul_sub_right {d : Nat} (A B C : CMat d) :
    mMul (mSub A B) C = mSub (mMul A C) (mMul B C) := by
  funext i j; unfold mMul mSub
  have h1 : finSumC d (fun k => (A i k - B i k) * C k j) =
            finSumC d (fun k => A i k * C k j + -(B i k * C k j)) := by
    apply finSumC_congr; intro k
    rw [ComplexQ.sub_eq_add_neg, ComplexQ.right_distrib, ComplexQ.neg_mul]
  rw [h1, finSumC_add, finSumC_neg]; rfl

theorem mMul_smulQ_left {d : Nat} (r : RatQ) (A B : CMat d) :
    mMul (mSmulQ r A) B = mSmulQ r (mMul A B) := by
  funext i j; unfold mMul mSmulQ
  rw [← finSumC_mul_left]; apply finSumC_congr; intro k; exact ComplexQ.mul_assoc ..

theorem mMul_smulQ_right {d : Nat} (A : CMat d) (r : RatQ) (B : CMat d) :
    mMul A (mSmulQ r B) = mSmulQ r (mMul A B) := by
  funext i j; unfold mMul mSmulQ
  rw [← finSumC_mul_left]; apply finSumC_congr; intro k
  rw [← ComplexQ.mul_assoc, ComplexQ.mul_comm (A i k) (ComplexQ.ofRat r), ComplexQ.mul_assoc]

theorem mDag_dag {d : Nat} (A : CMat d) : mDag (mDag A) = A := by
  funext i j; exact ComplexQ.conj_conj (A i j)

theorem mDag_sub {d : Nat} (A B : CMat d) : mDag (mSub A B) = mSub (mDag A) (mDag B) := by
  funext i j; exact ComplexQ.conj_sub (A j i) (B j i)

theorem mDag_mul {d : Nat} (A B : CMat d) : mDag (mMul A B) = mMul (mDag B) (mDag A) := by
  funext i j; unfold mDag mMul
  rw [finSumC_conj]; apply finSumC_congr; intro k
  rw [ComplexQ.conj_mul, ComplexQ.mul_comm]

theorem mTrace_add {d : Nat} (A B : CMat d) : mTrace (mAdd A B) = mTrace A + mTrace B :=
  finSumC_add (fun i => A i i) (fun i => B i i)

theorem mTrace_sub {d : Nat} (A B : CMat d) : mTrace (mSub A B) = mTrace A - mTrace B := by
  unfold mTrace mSub
  have : (fun i => A i i - B i i) = (fun i => A i i + -(B i i)) := rfl
  rw [this, finSumC_add, finSumC_neg]; rfl

theorem mTrace_smulQ {d : Nat} (r : RatQ) (A : CMat d) :
    mTrace (mSmulQ r A) = ComplexQ.ofRat r * mTrace A :=
  finSumC_mul_left (ComplexQ.ofRat r) (fun i => A i i)

/-- **Audit Theorem 6 (`mTrace_mul_comm`).** Complex cyclic trace `Tr(AB) = Tr(BA)`. -/
theorem mTrace_mul_comm {d : Nat} (A B : CMat d) : mTrace (mMul A B) = mTrace (mMul B A) := by
  unfold mTrace mMul
  rw [finSumC_comm]
  apply finSumC_congr; intro i; apply finSumC_congr; intro j
  exact ComplexQ.mul_comm (A j i) (B i j)

theorem mMul_diagQ_left {d : Nat} (v : Fin d → RatQ) (A : CMat d) :
    mMul (mDiagQ v) A = fun i j => ComplexQ.ofRat (v i) * A i j := by
  funext i j; unfold mMul mDiagQ
  have hcongr : finSumC d (fun k => (if i = k then ComplexQ.ofRat (v i) else 0) * A k j) =
                finSumC d (fun k => if k = i then ComplexQ.ofRat (v i) * A i j else 0) := by
    apply finSumC_congr; intro k
    by_cases h : k = i
    · rw [h]; simp
    · have h' : i ≠ k := fun he => h he.symm; simp [h, h', ComplexQ.zero_mul]
  rw [hcongr, finSumC_single]

theorem mMul_diagQ_right {d : Nat} (A : CMat d) (v : Fin d → RatQ) :
    mMul A (mDiagQ v) = fun i j => A i j * ComplexQ.ofRat (v j) := by
  funext i j; unfold mMul mDiagQ
  have hcongr : finSumC d (fun k => A i k * (if k = j then ComplexQ.ofRat (v k) else 0)) =
                finSumC d (fun k => if k = j then A i j * ComplexQ.ofRat (v j) else 0) := by
    apply finSumC_congr; intro k
    by_cases h : k = j
    · rw [h]; simp
    · simp [h, ComplexQ.mul_zero]
  rw [hcongr, finSumC_single]

theorem mDiagQ_mul_diagQ {d : Nat} (u v : Fin d → RatQ) :
    mMul (mDiagQ u) (mDiagQ v) = mDiagQ (fun i => u i * v i) := by
  rw [mMul_diagQ_left]; funext i j; unfold mDiagQ
  by_cases h : i = j
  · subst h; simp [ComplexQ.ofRat_mul]
  · simp [h, ComplexQ.mul_zero]

/-! ## Part 3: KMS Inner Product, Adjoint Symmetry, and Energy Pinching (Section 2) -/

def kmsInner {d : Nat} (s : Fin d → RatQ) (A B : CMat d) : ComplexQ :=
  mTrace (mMul (mDiagQ s) (mMul (mDag A) (mMul (mDiagQ s) B)))

def kmsNormSq {d : Nat} (s : Fin d → RatQ) (A : CMat d) : RatQ :=
  (kmsInner s A A).re

/-- **Audit Theorem 7 (`kmsInner_eq_doubleSum`).**
    `⟨A, B⟩_σ = ∑_{i,j} s_i s_j conj(A_{ij}) B_{ij}`. -/
theorem kmsInner_eq_doubleSum {d : Nat} (s : Fin d → RatQ) (A B : CMat d) :
    kmsInner s A B =
    finSumC d (fun i => finSumC d (fun j =>
      ComplexQ.ofRat (s i * s j) * (ComplexQ.conj (A i j) * B i j))) := by
  unfold kmsInner mTrace
  rw [mMul_diagQ_left, mMul_diagQ_left]
  unfold mMul mDag
  have h1 : finSumC d (fun j => ComplexQ.ofRat (s j) * finSumC d (fun i => ComplexQ.conj (A i j) * (ComplexQ.ofRat (s i) * B i j))) =
            finSumC d (fun j => finSumC d (fun i => ComplexQ.ofRat (s i * s j) * (ComplexQ.conj (A i j) * B i j))) := by
    apply finSumC_congr; intro j
    rw [← finSumC_mul_left]
    apply finSumC_congr; intro i
    rw [ComplexQ.ofRat_mul]; ac_rfl
  rw [h1, finSumC_comm]

theorem kmsNormSq_eq_doubleSum {d : Nat} (s : Fin d → RatQ) (A : CMat d) :
    kmsNormSq s A =
    finSumQ d (fun i => finSumQ d (fun j => (s i * s j) * ComplexQ.normSq (A i j))) := by
  unfold kmsNormSq
  rw [kmsInner_eq_doubleSum, finSumC_re]
  apply finSumQ_congr; intro i; rw [finSumC_re]
  apply finSumQ_congr; intro j; rw [ComplexQ.re_ofRat_mul, ComplexQ.re_conj_mul_self]

/-- **Audit Theorem 8 (`kmsNormSq_nonneg`).** `‖A‖_{2,σ}² ≥ 0` for any `s_i ≥ 0`. -/
theorem kmsNormSq_nonneg {d : Nat} {s : Fin d → RatQ} (hs : ∀ i, 0 ≤ s i) (A : CMat d) :
    0 ≤ kmsNormSq s A := by
  rw [kmsNormSq_eq_doubleSum]
  refine finSumQ_nonneg (fun i => finSumQ_nonneg (fun j => ?_))
  exact RatQ.mul_nonneg (RatQ.mul_nonneg (hs i) (hs j)) (ComplexQ.normSq_nonneg (A i j))

/-- **Audit Theorem 9 (`kmsNormSq_eq_zero_iff`).**
    For faithful `σ` (`s_i > 0`), `‖A‖_{2,σ}² = 0 ↔ A = 0`. -/
theorem kmsNormSq_eq_zero_iff {d : Nat} {s : Fin d → RatQ} (hs : ∀ i, 0 < s i) (A : CMat d) :
    kmsNormSq s A = 0 ↔ A = mZero := by
  rw [kmsNormSq_eq_doubleSum]
  constructor
  · intro hz
    have hrow := finSumQ_eq_zero_of_nonneg
      (fun i => finSumQ_nonneg (fun j => RatQ.mul_nonneg (RatQ.mul_nonneg (hs i).1 (hs j).1) (ComplexQ.normSq_nonneg (A i j)))) hz
    funext i j
    have hij := finSumQ_eq_zero_of_nonneg
      (fun k => RatQ.mul_nonneg (RatQ.mul_nonneg (hs i).1 (hs k).1) (ComplexQ.normSq_nonneg (A i k))) (hrow i) j
    have hsp : 0 < s i * s j := RatQ.mul_pos (hs i) (hs j)
    have hnsq : ComplexQ.normSq (A i j) = 0 := by
      have hm := congrArg (fun t => RatQ.inv (s i * s j) * t) hij
      rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel hsp.2.symm, RatQ.one_mul, RatQ.mul_zero] at hm
      exact hm
    exact (ComplexQ.normSq_eq_zero_iff (A i j)).mp hnsq
  · intro hA; rw [hA]
    have : ∀ i j, (s i * s j) * ComplexQ.normSq (mZero i j) = 0 := by
      intro i j; have h0 : ComplexQ.normSq (0 : ComplexQ) = 0 := (ComplexQ.normSq_eq_zero_iff 0).mpr rfl
      show (s i * s j) * ComplexQ.normSq 0 = 0; rw [h0, RatQ.mul_zero]
    rw [finSumQ_congr (fun i => (finSumQ_congr (fun j => this i j)).trans (finSumQ_zero d)), finSumQ_zero]

/-- **Audit Theorem 10 (`kmsNormSq_dag`).** Adjoint invariance `‖A†‖_{2,σ}² = ‖A‖_{2,σ}²`. -/
theorem kmsNormSq_dag {d : Nat} (s : Fin d → RatQ) (A : CMat d) :
    kmsNormSq s (mDag A) = kmsNormSq s A := by
  rw [kmsNormSq_eq_doubleSum, kmsNormSq_eq_doubleSum, finSumQ_comm]
  apply finSumQ_congr; intro i; apply finSumQ_congr; intro j
  unfold mDag; rw [RatQ.mul_comm (s j) (s i), ComplexQ.normSq_conj]

/-- **Audit Theorem 11 (`kmsNormSq_comm_dag_of_herm`).**
    For any Hermitian observable `O = O†`, `‖[S†, O]‖_{2,σ}² = ‖[S, O]‖_{2,σ}²`. -/
theorem kmsNormSq_comm_dag_of_herm {d : Nat} (s : Fin d → RatQ) (S O : CMat d)
    (hO : mDag O = O) :
    kmsNormSq s (mComm (mDag S) O) = kmsNormSq s (mComm S O) := by
  have hdag : mDag (mComm S O) = mNeg (mComm (mDag S) O) := by
    unfold mComm; rw [mDag_sub, mDag_mul, mDag_mul, hO]
    funext i j; unfold mSub mNeg
    change mMul O (mDag S) i j - mMul (mDag S) O i j = -(mMul (mDag S) O i j - mMul O (mDag S) i j)
    rw [ComplexQ.sub_eq_add_neg, ComplexQ.sub_eq_add_neg, ComplexQ.neg_add,
        ComplexQ.neg_neg, ComplexQ.add_comm]
  have hneg : kmsNormSq s (mNeg (mComm (mDag S) O)) = kmsNormSq s (mComm (mDag S) O) := by
    rw [kmsNormSq_eq_doubleSum, kmsNormSq_eq_doubleSum]
    apply finSumQ_congr; intro i; apply finSumQ_congr; intro j
    unfold mNeg; rw [ComplexQ.normSq_neg]
  rw [← hneg, ← hdag, kmsNormSq_dag]

noncomputable def energyPinch {d : Nat} (E : Fin d → RatQ) (X : CMat d) : CMat d :=
  fun i j => open Classical in if E i = E j then X i j else 0

/-- **Audit Theorem 12 (`energyPinch_idempotent`).** `Δ_H(Δ_H(X)) = Δ_H(X)` for arbitrary degenerate `E`. -/
theorem energyPinch_idempotent {d : Nat} (E : Fin d → RatQ) (X : CMat d) :
    energyPinch E (energyPinch E X) = energyPinch E X := by
  funext i j; unfold energyPinch
  open Classical in by_cases h : E i = E j <;> simp [h]

/-- **Audit Theorem 13 (`energyPinch_self_adjoint`).**
    Hilbert-Schmidt self-adjointness `Tr(A† Δ_H(B)) = Tr(Δ_H(A)† B)` for arbitrary degenerate `E`. -/
theorem energyPinch_self_adjoint {d : Nat} (E : Fin d → RatQ) (A B : CMat d) :
    mTrace (mMul (mDag A) (energyPinch E B)) = mTrace (mMul (mDag (energyPinch E A)) B) := by
  unfold mTrace mMul mDag energyPinch
  apply finSumC_congr; intro i; apply finSumC_congr; intro k
  split
  · rfl
  · rw [ComplexQ.conj_zero, ComplexQ.zero_mul, ComplexQ.mul_zero]

def InBohrSector {d : Nat} (E : Fin d → RatQ) (ν : RatQ) (X : CMat d) : Prop :=
  ∀ i j, X i j ≠ 0 → E j - E i = ν

def gklsDiss {d : Nat} (L X : CMat d) : CMat d :=
  let half := RatQ.mk 1 2 (by omega)
  let LtL := mMul (mDag L) L
  mSub (mMul (mMul L X) (mDag L)) (mSmulQ half (mAdd (mMul LtL X) (mMul X LtL)))

def gklsHeis {d : Nat} (L O : CMat d) : CMat d :=
  let half := RatQ.mk 1 2 (by omega)
  let LtL := mMul (mDag L) L
  mSub (mMul (mMul (mDag L) O) L) (mSmulQ half (mAdd (mMul LtL O) (mMul O LtL)))

def dirichletSingle {d : Nat} (s : Fin d → RatQ) (γ : RatQ) (L O : CMat d) : RatQ :=
  -(kmsInner s O (mSmulQ γ (gklsHeis L O))).re

private theorem bohr_mul_sector {d : Nat} (E : Fin d → RatQ) (ν₁ ν₂ : RatQ) (A B : CMat d)
    (hA : InBohrSector E ν₁ A) (hB : InBohrSector E ν₂ B) :
    InBohrSector E (ν₁ + ν₂) (mMul A B) := by
  intro i j hne; apply Classical.byContradiction; intro hdiff; apply hne; unfold mMul
  rw [finSumC_congr (g := fun _ => 0)]
  · exact finSumC_zero d
  · intro k; open Classical in
    by_cases h1 : A i k = 0
    · rw [h1, ComplexQ.zero_mul]
    · by_cases h2 : B k j = 0
      · rw [h2, ComplexQ.mul_zero]
      · exfalso; apply hdiff
        have e1 := hA i k h1; have e2 := hB k j h2; rw [← e1, ← e2]
        show E j + (-E i) = (E k + (-E i)) + (E j + (-E k))
        rw [RatQ.add_comm (E k + (-E i)), RatQ.add_assoc, ← RatQ.add_assoc (-E k),
            RatQ.neg_add_cancel, RatQ.zero_add]

private theorem bohr_dag_sector {d : Nat} (E : Fin d → RatQ) (ν : RatQ) (A : CMat d)
    (hA : InBohrSector E ν A) : InBohrSector E (-ν) (mDag A) := by
  intro i j hne
  have hne' : A j i ≠ 0 := by intro h; apply hne; unfold mDag; rw [h, ComplexQ.conj_zero]
  have e := hA j i hne'; rw [← e]
  show E j + (-E i) = -(E i + (-E j))
  rw [RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]

/-- **Audit Theorem 14 (`davies_bohr_sector_invariant`).**
    Every Davies Bohr dissipator `D_L` (`L ∈ B_ω`) maps every Bohr sector `B_ν` into itself. -/
theorem davies_bohr_sector_invariant {d : Nat} (E : Fin d → RatQ) (ω ν : RatQ) (L X : CMat d)
    (hL : InBohrSector E ω L) (hX : InBohrSector E ν X) :
    InBohrSector E ν (gklsDiss L X) := by
  have hLd : InBohrSector E (-ω) (mDag L) := bohr_dag_sector E ω L hL
  have h1 : InBohrSector E ν (mMul (mMul L X) (mDag L)) := by
    have hLX := bohr_mul_sector E ω ν L X hL hX
    have hLXd := bohr_mul_sector E (ω + ν) (-ω) (mMul L X) (mDag L) hLX hLd
    have heq : (ω + ν) + (-ω) = ν := by
      rw [RatQ.add_comm ω ν, RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]
    rw [heq] at hLXd; exact hLXd
  have hLtL : InBohrSector E 0 (mMul (mDag L) L) := by
    have h := bohr_mul_sector E (-ω) ω (mDag L) L hLd hL; rw [RatQ.neg_add_cancel] at h; exact h
  have h2 : InBohrSector E ν (mMul (mMul (mDag L) L) X) := by
    have h := bohr_mul_sector E 0 ν (mMul (mDag L) L) X hLtL hX; rw [RatQ.zero_add] at h; exact h
  have h3 : InBohrSector E ν (mMul X (mMul (mDag L) L)) := by
    have h := bohr_mul_sector E ν 0 X (mMul (mDag L) L) hX hLtL; rw [RatQ.add_zero] at h; exact h
  intro i j hne; open Classical in apply Classical.byContradiction; intro hdiff; apply hne
  unfold gklsDiss mSub mSmulQ mAdd
  have z1 : mMul (mMul L X) (mDag L) i j = 0 := Classical.byContradiction fun hc => hdiff (h1 i j hc)
  have z2 : mMul (mMul (mDag L) L) X i j = 0 := Classical.byContradiction fun hc => hdiff (h2 i j hc)
  have z3 : mMul X (mMul (mDag L) L) i j = 0 := Classical.byContradiction fun hc => hdiff (h3 i j hc)
  rw [z1, z2, z3, ComplexQ.add_zero, ComplexQ.mul_zero, ComplexQ.sub_eq_add_neg,
      ComplexQ.neg_zero, ComplexQ.add_zero]

/-- **Audit Theorem 15 (`davies_commutes_energyPinch`).**
    For arbitrary (possibly degenerate) `H` and any Bohr operator `L ∈ B_ω`,
    `D_L(Δ_H(X)) = Δ_H(D_L(X))` (exact covariance underlying unconditional `Δ_H`-MONO). -/
theorem davies_commutes_energyPinch {d : Nat} (E : Fin d → RatQ) (ω : RatQ) (L X : CMat d)
    (hL : InBohrSector E ω L) :
    gklsDiss L (energyPinch E X) = energyPinch E (gklsDiss L X) := by
  have hLd : InBohrSector E (-ω) (mDag L) := bohr_dag_sector E ω L hL
  have hLtL : InBohrSector E 0 (mMul (mDag L) L) := by
    have h := bohr_mul_sector E (-ω) ω (mDag L) L hLd hL; rw [RatQ.neg_add_cancel] at h; exact h
  have hmul_zero_left : ∀ (A : CMat d), InBohrSector E 0 A →
      mMul A (energyPinch E X) = energyPinch E (mMul A X) := by
    intro A hA; funext i j; unfold mMul energyPinch
    open Classical in
    by_cases hij : E i = E j
    · simp only [hij, ↓reduceIte]; apply finSumC_congr; intro k
      by_cases hak : A i k = 0
      · rw [hak, ComplexQ.zero_mul, ComplexQ.zero_mul]
      · have hek : E k - E i = 0 := hA i k hak
        have hki : E k = E i := by
          have := congrArg (fun t => t + E i) hek
          have hsub : (E k - E i) + E i = E k := by
            show (E k + (-E i)) + E i = E k; rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
          rw [hsub, RatQ.zero_add] at this; exact this
        have hkj : E k = E j := hki.trans hij; simp [hkj]
    · simp only [hij, ↓reduceIte]
      rw [finSumC_congr (g := fun _ => 0)]
      · exact finSumC_zero d
      · intro k
        by_cases hak : A i k = 0
        · rw [hak, ComplexQ.zero_mul]
        · have hek : E k - E i = 0 := hA i k hak
          have hki : E k = E i := by
            have := congrArg (fun t => t + E i) hek
            have hsub : (E k - E i) + E i = E k := by
              show (E k + (-E i)) + E i = E k; rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
            rw [hsub, RatQ.zero_add] at this; exact this
          have hkj : E k ≠ E j := fun h => hij (hki.symm.trans h); simp [hkj, ComplexQ.mul_zero]
  have hmul_zero_right : ∀ (A : CMat d), InBohrSector E 0 A →
      mMul (energyPinch E X) A = energyPinch E (mMul X A) := by
    intro A hA; funext i j; unfold mMul energyPinch
    open Classical in
    by_cases hij : E i = E j
    · simp only [hij, ↓reduceIte]; apply finSumC_congr; intro k
      by_cases hak : A k j = 0
      · rw [hak, ComplexQ.mul_zero, ComplexQ.mul_zero]
      · have hek : E j - E k = 0 := hA k j hak
        have hjk : E j = E k := by
          have := congrArg (fun t => t + E k) hek
          have hsub : (E j - E k) + E k = E j := by
            show (E j + (-E k)) + E k = E j; rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
          rw [hsub, RatQ.zero_add] at this; exact this
        have hik : E i = E k := hij.trans hjk
        split
        · rfl
        · contradiction
    · simp only [hij, ↓reduceIte]
      rw [finSumC_congr (g := fun _ => 0)]
      · exact finSumC_zero d
      · intro k
        by_cases hak : A k j = 0
        · rw [hak, ComplexQ.mul_zero]
        · have hek : E j - E k = 0 := hA k j hak
          have hjk : E j = E k := by
            have := congrArg (fun t => t + E k) hek
            have hsub : (E j - E k) + E k = E j := by
              show (E j + (-E k)) + E k = E j; rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
            rw [hsub, RatQ.zero_add] at this; exact this
          have hik : E i ≠ E k := fun h => hij (h.trans hjk.symm); simp [hik, ComplexQ.zero_mul]
  have hconj : mMul (mMul L (energyPinch E X)) (mDag L) =
               energyPinch E (mMul (mMul L X) (mDag L)) := by
    funext i j; unfold mMul energyPinch
    open Classical in
    by_cases hij : E i = E j
    · simp only [hij, ↓reduceIte]; apply finSumC_congr; intro l
      by_cases hlj : mDag L l j = 0
      · rw [hlj, ComplexQ.mul_zero, ComplexQ.mul_zero]
      · congr 1; apply finSumC_congr; intro k
        by_cases hik : L i k = 0
        · rw [hik, ComplexQ.zero_mul, ComplexQ.zero_mul]
        · have e1 : E k - E i = ω := hL i k hik
          have e2 : E j - E l = -ω := hLd l j hlj
          have hkl : E k = E l := by
            have hsum : (E k - E i) + (E j - E l) = 0 := by rw [e1, e2, RatQ.add_neg_cancel]
            rw [hij] at hsum
            have halg : (E k - E j) + (E j - E l) = E k - E l := by
              show (E k + (-E j)) + (E j + (-E l)) = E k + (-E l)
              rw [RatQ.add_assoc, ← RatQ.add_assoc (-E j), RatQ.neg_add_cancel, RatQ.zero_add]
            rw [halg] at hsum
            have := congrArg (fun t => t + E l) hsum
            have hsub : (E k - E l) + E l = E k := by
              show (E k + (-E l)) + E l = E k; rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
            rw [hsub, RatQ.zero_add] at this; exact this
          simp [hkl]
    · simp only [hij, ↓reduceIte]
      rw [finSumC_congr (g := fun _ => 0)]
      · exact finSumC_zero d
      · intro l
        by_cases hlj : mDag L l j = 0
        · rw [hlj, ComplexQ.mul_zero]
        · have hinner : finSumC d (fun k => L i k * (if E k = E l then X k l else 0)) = 0 := by
            rw [finSumC_congr (g := fun _ => 0)]
            · exact finSumC_zero d
            · intro k
              by_cases hik : L i k = 0
              · rw [hik, ComplexQ.zero_mul]
              · have e1 : E k - E i = ω := hL i k hik
                have e2 : E j - E l = -ω := hLd l j hlj
                have hnekl : E k ≠ E l := by
                  intro hkl; apply hij
                  have hsum : (E k - E i) + (E j - E l) = 0 := by rw [e1, e2, RatQ.add_neg_cancel]
                  rw [hkl] at hsum
                  have halg : (E l - E i) + (E j - E l) = E j - E i := by
                    show (E l + (-E i)) + (E j + (-E l)) = E j + (-E i)
                    rw [RatQ.add_comm (E l + (-E i)), RatQ.add_assoc, ← RatQ.add_assoc (-E l),
                        RatQ.neg_add_cancel, RatQ.zero_add]
                  rw [halg] at hsum
                  have := congrArg (fun t => t + E i) hsum
                  have hsub : (E j - E i) + E i = E j := by
                    show (E j + (-E i)) + E i = E j; rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
                  rw [hsub, RatQ.zero_add] at this; exact this.symm
                simp [hnekl, ComplexQ.mul_zero]
          rw [hinner, ComplexQ.zero_mul]
  dsimp only [gklsDiss]
  have h1 := hmul_zero_left (mMul (mDag L) L) hLtL
  have h2 := hmul_zero_right (mMul (mDag L) L) hLtL
  rw [hconj, h1, h2]
  funext i j; unfold energyPinch mSub mSmulQ mAdd
  open Classical in
  by_cases hij : E i = E j
  · simp only [hij, ↓reduceIte]
  · simp only [hij, ↓reduceIte, ComplexQ.add_zero, ComplexQ.mul_zero, ComplexQ.sub_eq_add_neg, ComplexQ.neg_zero]

/-! ### Exact 1-Qubit Witness Refuting General `Δ`-MONO for `Δ_X ≠ Δ_H` (Theorem 2.4) -/

def qubitLower : CMat 2 := fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0
def qubitRaise : CMat 2 := mDag qubitLower

def qubitDaviesL (X : CMat 2) : CMat 2 :=
  mAdd (mSmulQ 4 (gklsDiss qubitLower X)) (gklsDiss qubitRaise X)

def deltaX (X : CMat 2) : CMat 2 :=
  let half := ComplexQ.ofRat (RatQ.mk 1 2 (by omega))
  fun i j =>
    if i = j then half * (X ⟨0, by omega⟩ ⟨0, by omega⟩ + X ⟨1, by omega⟩ ⟨1, by omega⟩)
    else half * (X ⟨0, by omega⟩ ⟨1, by omega⟩ + X ⟨1, by omega⟩ ⟨0, by omega⟩)

def rhoWitness24 : CMat 2 :=
  mDiagQ (fun i => if i.val = 0 then RatQ.mk 3 5 (by omega) else RatQ.mk 2 5 (by omega))

private theorem finSumC_2 (f : Fin 2 → ComplexQ) :
    finSumC 2 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [finSumC, ComplexQ.zero_add]; rfl

private theorem finSumQ_2 (f : Fin 2 → RatQ) :
    finSumQ 2 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [finSumQ, RatQ.zero_add]; rfl

private theorem gklsDiss_qubitLower_diag (a b : RatQ) :
    gklsDiss qubitLower (mDiagQ (fun i => if i.val = 0 then a else b)) =
    mDiagQ (fun i => if i.val = 0 then b else -b) := by
  have hcz1 : ComplexQ.conj (1 : ComplexQ) = 1 := ComplexQ.conj_ofRat 1
  have hoz : ComplexQ.ofRat 0 = 0 := rfl
  have h1 : mMul (mDag qubitLower) qubitLower = mDiagQ (fun i => if i.val = 0 then 0 else 1) := by
    funext i j; unfold mMul mDag qubitLower mDiagQ; rw [finSumC_2]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      ext <;> (apply RatQ.eq_mk; decide)
  have h2 : mMul (mMul qubitLower (mDiagQ (fun i => if i.val = 0 then a else b))) (mDag qubitLower) =
            mDiagQ (fun i => if i.val = 0 then b else 0) := by
    funext i j; rw [mMul_diagQ_right]; unfold mMul mDag qubitLower mDiagQ; rw [finSumC_2]
    by_cases hij : i = j
    · subst hij
      match i with
      | ⟨0, _⟩ =>
        simp only [↓reduceIte, Nat.one_ne_zero, Nat.zero_ne_one, and_false, and_self,
                   ComplexQ.zero_mul, ComplexQ.one_mul, ComplexQ.zero_add, hcz1, ComplexQ.mul_one]
      | ⟨1, _⟩ =>
        simp only [↓reduceIte, Nat.one_ne_zero, Nat.zero_ne_one, and_false, false_and,
                   ComplexQ.zero_mul, ComplexQ.add_zero, hoz]
    · simp only [hij, ↓reduceIte]
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hij rfl)
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ =>
        simp only [Nat.one_ne_zero, Nat.zero_ne_one, and_false, false_and, ↓reduceIte,
                   ComplexQ.conj_zero, ComplexQ.zero_mul, ComplexQ.mul_zero, ComplexQ.add_zero]
  dsimp only [gklsDiss]; rw [h1, h2, mDiagQ_mul_diagQ, mDiagQ_mul_diagQ]
  funext i j; unfold mSub mSmulQ mAdd mDiagQ
  by_cases hij : i = j
  · subst hij
    match i with
    | ⟨0, _⟩ =>
      simp only [↓reduceIte, RatQ.zero_mul, RatQ.mul_zero, hoz, ComplexQ.add_zero, ComplexQ.mul_zero,
                 ComplexQ.sub_eq_add_neg, ComplexQ.neg_zero]
    | ⟨1, _⟩ =>
      simp only [↓reduceIte, Nat.one_ne_zero, RatQ.one_mul, RatQ.mul_one, hoz]
      have hhb : ComplexQ.ofRat (RatQ.mk 1 2 (by omega)) * (ComplexQ.ofRat b + ComplexQ.ofRat b) = ComplexQ.ofRat b := by
        rw [← ComplexQ.ofRat_add, ← ComplexQ.ofRat_mul]; congr 1
        have h2b : b + b = 2 * b := by
          have h11 : (2 : RatQ) = 1 + 1 := RatQ.eq_mk (by show 2 * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
          rw [h11, RatQ.right_distrib, RatQ.one_mul]
        rw [h2b, ← RatQ.mul_assoc]
        have hm : RatQ.mk 1 2 (by omega) * 2 = 1 := RatQ.eq_mk (by show (1 * 2) * 1 = 1 * (2 * 1); omega)
        rw [hm, RatQ.one_mul]
      rw [hhb, ComplexQ.sub_eq_add_neg, ComplexQ.zero_add]
      ext; rfl; exact RatQ.neg_zero.symm
  · simp only [hij, ↓reduceIte, ComplexQ.add_zero, ComplexQ.mul_zero,
               ComplexQ.sub_eq_add_neg, ComplexQ.neg_zero]

private theorem gklsDiss_qubitRaise_diag (a b : RatQ) :
    gklsDiss qubitRaise (mDiagQ (fun i => if i.val = 0 then a else b)) =
    mDiagQ (fun i => if i.val = 0 then -a else a) := by
  have hcz1 : ComplexQ.conj (1 : ComplexQ) = 1 := ComplexQ.conj_ofRat 1
  have hoz : ComplexQ.ofRat 0 = 0 := rfl
  have h1 : mMul (mDag qubitRaise) qubitRaise = mDiagQ (fun i => if i.val = 0 then 1 else 0) := by
    funext i j; unfold mMul qubitRaise mDag qubitLower mDiagQ; rw [finSumC_2]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      ext <;> (apply RatQ.eq_mk; decide)
  have h2 : mMul (mMul qubitRaise (mDiagQ (fun i => if i.val = 0 then a else b))) (mDag qubitRaise) =
            mDiagQ (fun i => if i.val = 0 then 0 else a) := by
    funext i j; rw [mMul_diagQ_right]; unfold mMul qubitRaise mDag qubitLower mDiagQ; rw [finSumC_2]
    by_cases hij : i = j
    · subst hij
      match i with
      | ⟨0, _⟩ =>
        simp only [↓reduceIte, Nat.one_ne_zero, Nat.zero_ne_one, and_false,
                   ComplexQ.conj_zero, ComplexQ.zero_mul, ComplexQ.add_zero, hoz]
      | ⟨1, _⟩ =>
        simp only [↓reduceIte, Nat.one_ne_zero, false_and, and_self,
                   ComplexQ.conj_zero, ComplexQ.zero_mul, ComplexQ.add_zero, hcz1,
                   ComplexQ.one_mul, ComplexQ.mul_one]
    · simp only [hij, ↓reduceIte]
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hij rfl)
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ =>
        simp only [Nat.one_ne_zero, Nat.zero_ne_one, and_false, false_and, ↓reduceIte,
                   ComplexQ.conj_zero, ComplexQ.zero_mul, ComplexQ.mul_zero, ComplexQ.add_zero]
  dsimp only [gklsDiss]; rw [h1, h2, mDiagQ_mul_diagQ, mDiagQ_mul_diagQ]
  funext i j; unfold mSub mSmulQ mAdd mDiagQ
  by_cases hij : i = j
  · subst hij
    match i with
    | ⟨0, _⟩ =>
      simp only [↓reduceIte, RatQ.one_mul, RatQ.mul_one, hoz]
      have hha : ComplexQ.ofRat (RatQ.mk 1 2 (by omega)) * (ComplexQ.ofRat a + ComplexQ.ofRat a) = ComplexQ.ofRat a := by
        rw [← ComplexQ.ofRat_add, ← ComplexQ.ofRat_mul]; congr 1
        have h2a : a + a = 2 * a := by
          have h11 : (2 : RatQ) = 1 + 1 := RatQ.eq_mk (by show 2 * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
          rw [h11, RatQ.right_distrib, RatQ.one_mul]
        rw [h2a, ← RatQ.mul_assoc]
        have hm : RatQ.mk 1 2 (by omega) * 2 = 1 := RatQ.eq_mk (by show (1 * 2) * 1 = 1 * (2 * 1); omega)
        rw [hm, RatQ.one_mul]
      rw [hha, ComplexQ.sub_eq_add_neg, ComplexQ.zero_add]
      ext; rfl; exact RatQ.neg_zero.symm
    | ⟨1, _⟩ =>
      simp only [↓reduceIte, Nat.one_ne_zero, RatQ.zero_mul, RatQ.mul_zero, hoz,
                 ComplexQ.add_zero, ComplexQ.mul_zero, ComplexQ.sub_eq_add_neg, ComplexQ.neg_zero]
  · simp only [hij, ↓reduceIte, ComplexQ.add_zero, ComplexQ.mul_zero,
               ComplexQ.sub_eq_add_neg, ComplexQ.neg_zero]

private theorem qubitDaviesL_diag (a b : RatQ) :
    qubitDaviesL (mDiagQ (fun i => if i.val = 0 then a else b)) =
    mDiagQ (fun i => if i.val = 0 then 4 * b - a else a - 4 * b) := by
  unfold qubitDaviesL
  rw [gklsDiss_qubitLower_diag, gklsDiss_qubitRaise_diag]
  funext i j; unfold mAdd mSmulQ mDiagQ
  by_cases hij : i = j
  · subst hij
    match i with
    | ⟨0, _⟩ =>
      simp only [↓reduceIte]
      rw [← ComplexQ.ofRat_mul, ← ComplexQ.ofRat_add]; rfl
    | ⟨1, _⟩ =>
      simp only [↓reduceIte, Nat.one_ne_zero]
      rw [← ComplexQ.ofRat_mul, ← ComplexQ.ofRat_add]
      congr 1; rw [RatQ.mul_neg, RatQ.add_comm]; rfl
  · simp only [hij, ↓reduceIte, ComplexQ.mul_zero, ComplexQ.add_zero]

private theorem qubitDaviesL_rhoWitness24 :
    qubitDaviesL rhoWitness24 = mDiagQ (fun i => if i.val = 0 then 1 else -1) := by
  unfold rhoWitness24; rw [qubitDaviesL_diag]
  funext i j; unfold mDiagQ
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [↓reduceIte]; congr 1; apply RatQ.eq_mk; decide
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => rfl

private theorem deltaX_rhoWitness24 :
    deltaX rhoWitness24 = mDiagQ (fun _ => RatQ.mk 1 2 (by omega)) := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
    unfold deltaX rhoWitness24 mDiagQ
    ext <;> (apply RatQ.eq_mk; decide)

/-- **Audit Theorem 16 (`qubit_deltaX_noncommute_witness`).**
    For `Δ_X ≠ Δ_H` on the 1-qubit Davies model (`γ_+ = 4, γ_- = 1`), `Δ_X ∘ L ≠ L ∘ Δ_X`
    at `ρ = diag(3/5, 2/5)`: `(Δ_X(L(ρ)))_{00} = 0 ≠ 3/2 = (L(Δ_X(ρ)))_{00}`. -/
theorem qubit_deltaX_noncommute_witness :
    (deltaX (qubitDaviesL rhoWitness24) ⟨0, by omega⟩ ⟨0, by omega⟩).re = 0 ∧
    (qubitDaviesL (deltaX rhoWitness24) ⟨0, by omega⟩ ⟨0, by omega⟩).re = RatQ.mk 3 2 (by omega) ∧
    deltaX (qubitDaviesL rhoWitness24) ≠ qubitDaviesL (deltaX rhoWitness24) := by
  have h1 : (deltaX (qubitDaviesL rhoWitness24) ⟨0, by omega⟩ ⟨0, by omega⟩).re = 0 := by
    rw [qubitDaviesL_rhoWitness24]; unfold deltaX mDiagQ
    apply RatQ.eq_mk; decide
  have h2 : (qubitDaviesL (deltaX rhoWitness24) ⟨0, by omega⟩ ⟨0, by omega⟩).re = RatQ.mk 3 2 (by omega) := by
    rw [deltaX_rhoWitness24]
    have hdiag : (mDiagQ (fun _ : Fin 2 => RatQ.mk 1 2 (by omega))) =
                 mDiagQ (fun i : Fin 2 => if i.val = 0 then RatQ.mk 1 2 (by omega) else RatQ.mk 1 2 (by omega)) := by
      funext i j; unfold mDiagQ; by_cases h : i = j <;> simp [h]
    rw [hdiag, qubitDaviesL_diag]; unfold mDiagQ
    apply RatQ.eq_mk; decide
  refine ⟨h1, h2, fun heq => ?_⟩
  have hre : (deltaX (qubitDaviesL rhoWitness24) ⟨0, by omega⟩ ⟨0, by omega⟩).re =
             (qubitDaviesL (deltaX rhoWitness24) ⟨0, by omega⟩ ⟨0, by omega⟩).re := by rw [heq]
  rw [h1, h2] at hre
  have hq := Quotient.exact hre
  unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at hq; simp at hq

/-- **Audit Theorem 17 (`qubit_deltaX_coherence_creation_witness`).**
    At `ρ = diag(3/5, 2/5)` under `qubitDaviesL`, `(L(ρ))_{00} = +1`, `(L(ρ))_{11} = -1`,
    and the exact Frobenius coherence loss rate `-2 Tr((ρ - Δ_X(ρ)) L(ρ)) = -2/5 < 0`,
    refuting general `Δ`-MONO when `Δ ≠ Δ_H`. -/
theorem qubit_deltaX_coherence_creation_witness :
    (qubitDaviesL rhoWitness24 ⟨0, by omega⟩ ⟨0, by omega⟩).re = 1 ∧
    (qubitDaviesL rhoWitness24 ⟨1, by omega⟩ ⟨1, by omega⟩).re = -1 ∧
    (- (2 : RatQ) * (mTrace (mMul (mSub rhoWitness24 (deltaX rhoWitness24)) (qubitDaviesL rhoWitness24))).re) =
      RatQ.mk (-2) 5 (by omega) ∧
    (- (2 : RatQ) * (mTrace (mMul (mSub rhoWitness24 (deltaX rhoWitness24)) (qubitDaviesL rhoWitness24))).re) < 0 := by
  have h00 : (qubitDaviesL rhoWitness24 ⟨0, by omega⟩ ⟨0, by omega⟩).re = 1 := by
    rw [qubitDaviesL_rhoWitness24]; rfl
  have h11 : (qubitDaviesL rhoWitness24 ⟨1, by omega⟩ ⟨1, by omega⟩).re = -1 := by
    rw [qubitDaviesL_rhoWitness24]; rfl
  have hrate : (- (2 : RatQ) * (mTrace (mMul (mSub rhoWitness24 (deltaX rhoWitness24)) (qubitDaviesL rhoWitness24))).re) =
      RatQ.mk (-2) 5 (by omega) := by
    rw [deltaX_rhoWitness24, qubitDaviesL_rhoWitness24]
    rw [mMul_diagQ_right]; unfold mTrace rhoWitness24 mSub mDiagQ; rw [finSumC_2]
    apply RatQ.eq_mk; decide
  refine ⟨h00, h11, hrate, ?_⟩
  rw [hrate]
  refine ⟨by show (-2 : Int) * 1 ≤ 0 * 5; omega, fun h => ?_⟩
  have hq := Quotient.exact h
  unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at hq; simp at hq

/-! ## Part 4: Correlator Envelope Inheritance, Saturation, and Falsifier (Section 3) -/

/-- **Audit Theorem 18 (`discrete_fourier_envelope_bound`).**
    If `G_k ≤ g_k * f` and `w_k ≥ 0` on quadrature nodes `k ∈ Fin n`, then
    `∑_k w_k G_k ≤ (∑_k w_k g_k) * f`. -/
theorem discrete_fourier_envelope_bound {n : Nat} (w G g : Fin n → RatQ) (f : RatQ)
    (hw : ∀ k, 0 ≤ w k) (hG : ∀ k, G k ≤ g k * f) :
    finSumQ n (fun k => w k * G k) ≤ (finSumQ n (fun k => w k * g k)) * f := by
  rw [← finSumQ_mul_right]
  refine finSumQ_le_finSumQ (fun k => ?_)
  rw [RatQ.mul_assoc]
  exact RatQ.mul_le_mul_of_nonneg_left (hG k) (hw k)

/-- **Audit Theorem 19 (`lorentzian_zero_freq_saturation`).**
    For `G(t; ε) = f(ε) e^{-λ|t|}` (`λ > 0`), `γ(ω; ε) = (2λ / (λ² + ω²)) f(ε)` achieves
    exact equality with `‖g‖_{L¹} f(ε) = (2/λ) f(ε)` at `ω = 0`, and `< (2/λ) f(ε)` for `ω ≠ 0`. -/
theorem lorentzian_zero_freq_saturation {lam ω f : RatQ} (hlam : 0 < lam) (hf : 0 < f) :
    ((2 * lam) / (lam * lam + 0 * 0)) * f = (2 / lam) * f ∧
    (ω ≠ 0 → ((2 * lam) / (lam * lam + ω * ω)) * f < (2 / lam) * f) := by
  have hlam0 : lam ≠ 0 := hlam.2.symm
  have hl2 : 0 < lam * lam := RatQ.mul_pos hlam hlam
  have hsat : ((2 * lam) / (lam * lam + 0 * 0)) * f = (2 / lam) * f := by
    rw [RatQ.zero_mul, RatQ.add_zero]; congr 1
    have hinv : RatQ.inv (lam * lam) = RatQ.inv lam * RatQ.inv lam := by
      have hmul : (lam * lam) * (RatQ.inv lam * RatQ.inv lam) = 1 := by
        calc (lam * lam) * (RatQ.inv lam * RatQ.inv lam)
            = (lam * RatQ.inv lam) * (lam * RatQ.inv lam) := by ac_rfl
          _ = 1 * 1 := by rw [RatQ.mul_inv_cancel hlam0]
          _ = 1 := RatQ.one_mul 1
      have h2 := congrArg (fun t => RatQ.inv (lam * lam) * t) hmul
      rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel hl2.2.symm, RatQ.one_mul, RatQ.mul_one] at h2
      exact h2.symm
    show (2 * lam) * RatQ.inv (lam * lam) = 2 * RatQ.inv lam
    rw [hinv, RatQ.mul_assoc, ← RatQ.mul_assoc lam (RatQ.inv lam), RatQ.mul_inv_cancel hlam0, RatQ.one_mul]
  refine ⟨hsat, fun hω => ?_⟩
  have hω2 : 0 < ω * ω := ⟨RatQ.sq_nonneg ω, fun hz => hω (RatQ.sq_eq_zero_iff.mp hz.symm)⟩
  have hden_pos : 0 < lam * lam + ω * ω := RatQ.add_pos_of_pos_of_nonneg hl2 hω2.1
  have hlt_den : lam * lam < lam * lam + ω * ω := by
    rw [RatQ.lt_iff_pos_sub]
    have hsub : (lam * lam + ω * ω) - lam * lam = ω * ω := by
      show (lam * lam + ω * ω) + -(lam * lam) = ω * ω
      rw [RatQ.add_comm (lam * lam) (ω * ω), RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]
    rw [hsub]; exact hω2
  have hnum_pos : 0 < 2 * lam := RatQ.mul_pos (RatQ.pos_of_nat (n := 2) (by omega)) hlam
  have hinv_lt : RatQ.inv (lam * lam + ω * ω) < RatQ.inv (lam * lam) := by
    refine ⟨RatQ.inv_le_inv_of_le hl2 hlt_den.1, fun heq => hlt_den.2 ?_⟩
    have hi := congrArg (fun t => (lam * lam + ω * ω) * (t * (lam * lam))) heq
    rw [← RatQ.mul_assoc, RatQ.mul_inv_cancel hden_pos.2.symm, RatQ.one_mul,
        RatQ.inv_mul_cancel hl2.2.symm, RatQ.mul_one] at hi
    exact hi
  have hlt_frac : (2 * lam) / (lam * lam + ω * ω) < (2 * lam) / (lam * lam) := by
    refine ⟨RatQ.mul_le_mul_of_nonneg_left hinv_lt.1 hnum_pos.1, fun heq => hinv_lt.2 ?_⟩
    have hm := congrArg (fun t => RatQ.inv (2 * lam) * t) heq
    show RatQ.inv (lam * lam + ω * ω) = RatQ.inv (lam * lam)
    have hl : RatQ.inv (2 * lam) * ((2 * lam) * RatQ.inv (lam * lam + ω * ω)) = RatQ.inv (lam * lam + ω * ω) := by
      rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel hnum_pos.2.symm, RatQ.one_mul]
    have hr : RatQ.inv (2 * lam) * ((2 * lam) * RatQ.inv (lam * lam)) = RatQ.inv (lam * lam) := by
      rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel hnum_pos.2.symm, RatQ.one_mul]
    rw [← hl, ← hr]; exact hm
  have heq_r : (2 * lam) / (lam * lam) = 2 / lam := by
    have := congrArg (fun t => t * RatQ.inv f) hsat
    rw [RatQ.mul_assoc, RatQ.mul_inv_cancel hf.2.symm, RatQ.mul_one,
        RatQ.mul_assoc, RatQ.mul_inv_cancel hf.2.symm, RatQ.mul_one,
        RatQ.zero_mul, RatQ.add_zero] at this
    exact this
  rw [heq_r] at hlt_frac
  refine ⟨RatQ.mul_le_mul_of_nonneg_right hlt_frac.1 hf.1, fun heq => hlt_frac.2 ?_⟩
  have hm := congrArg (fun t => t * RatQ.inv f) heq
  rw [RatQ.mul_assoc, RatQ.mul_inv_cancel hf.2.symm, RatQ.mul_one,
      RatQ.mul_assoc, RatQ.mul_inv_cancel hf.2.symm, RatQ.mul_one] at hm
  exact hm

/-- **Audit Theorem 20 (`stretching_memory_corr_falsifier`).**
    For `G(t; ε) = e^{-|t|/(1+ε)}`, `|G(0; ε)| = 1` stays bounded while `γ(0; ε) = 2(1 + ε)`
    exceeds any proposed constant bound `M ≥ 0` at `ε = M`. -/
theorem stretching_memory_corr_falsifier (M : RatQ) (hM : 0 ≤ M) :
    M < 2 * (1 + M) := by
  rw [RatQ.lt_iff_pos_sub]
  have halg : 2 * (1 + M) - M = 2 + M := by
    rw [RatQ.left_distrib, RatQ.mul_one]
    have h2m : 2 * M = M + M := by
      have h11 : (2 : RatQ) = 1 + 1 := RatQ.eq_mk (by show 2 * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
      rw [h11, RatQ.right_distrib, RatQ.one_mul]
    show (2 + 2 * M) + (-M) = 2 + M
    rw [h2m]
    calc (2 + (M + M)) + (-M) = (2 + M) + (M + (-M)) := by ac_rfl
      _ = (2 + M) + 0 := by rw [RatQ.add_neg_cancel]
      _ = 2 + M := RatQ.add_zero _
  rw [halg]
  exact RatQ.add_pos_of_pos_of_nonneg (RatQ.pos_of_nat (n := 2) (by omega)) hM

/-! ## Part 5: Dual RIP-U Upper Envelopes & Directionality Separation (Section 4) -/

/-- **Audit Theorem 21 (`bridge_global_factor_two_improvement`).**
    Under sharpened `‖log ρ - log Δ_H[ρ]‖_∞ ≤ L` (Theorem 1), `‖L_D(ρ)‖_1 ≤ 2 N_B ḡ M² f`,
    and `C_{Δ_H}(ρ) ≥ c_min > 0`, the loss ratio satisfies `r(ρ) ≤ (2 N_B ḡ M² L / c_min) f`
    (exact factor-of-2 improvement over Version 1 Proposition 4.5). -/
theorem bridge_global_factor_two_improvement
    (NB gbar M2 L cmin f loss C : RatQ)
    (hNB : 0 ≤ NB) (hg : 0 ≤ gbar) (hM : 0 ≤ M2) (hL : 0 ≤ L) (hf : 0 ≤ f)
    (hc : 0 < cmin) (hC : cmin ≤ C)
    (hloss : loss ≤ (2 * NB * gbar * M2 * f) * L) :
    loss / C ≤ ((2 * NB * gbar * M2 * L) / cmin) * f := by
  have hCpos : 0 < C := ⟨RatQ.le_trans hc.1 hC, fun hz => hc.2 (RatQ.le_antisymm hc.1 (hz ▸ hC))⟩
  have hnum_eq : (2 * NB * gbar * M2 * f) * L = (2 * NB * gbar * M2 * L) * f := by
    rw [RatQ.mul_assoc (2 * NB * gbar * M2) f L, RatQ.mul_comm f L, ← RatQ.mul_assoc]
  rw [hnum_eq] at hloss
  have hstep1 : loss / C ≤ ((2 * NB * gbar * M2 * L) * f) / C :=
    RatQ.div_le_div_of_nonneg_right hloss hCpos
  have hnn : 0 ≤ (2 * NB * gbar * M2 * L) * f := by
    have h2 : (0 : RatQ) ≤ 2 := (RatQ.pos_of_nat (n := 2) (by omega)).1
    exact RatQ.mul_nonneg (RatQ.mul_nonneg (RatQ.mul_nonneg (RatQ.mul_nonneg (RatQ.mul_nonneg h2 hNB) hg) hM) hL) hf
  have hinv : RatQ.inv C ≤ RatQ.inv cmin := RatQ.inv_le_inv_of_le hc hC
  have hstep2 : ((2 * NB * gbar * M2 * L) * f) / C ≤ ((2 * NB * gbar * M2 * L) * f) / cmin :=
    RatQ.mul_le_mul_of_nonneg_left hinv hnn
  have hrearr : ((2 * NB * gbar * M2 * L) * f) / cmin = ((2 * NB * gbar * M2 * L) / cmin) * f := by
    show ((2 * NB * gbar * M2 * L) * f) * RatQ.inv cmin = ((2 * NB * gbar * M2 * L) * RatQ.inv cmin) * f
    rw [RatQ.mul_assoc, RatQ.mul_comm f (RatQ.inv cmin), ← RatQ.mul_assoc]
  rw [hrearr] at hstep2
  exact RatQ.le_trans hstep1 hstep2

/-- **Audit Theorem 22 (`linearized_ripu_temperature_uniform_bound`).**
    Combining KMS detailed balance `√(γ(ω)γ(-ω)) = q² γ(|ω|)` (`q = e^{-β|ω|/4} ∈ (0, 1]`),
    rate envelope `γ_r ≤ g_r * f`, and global commutator bound `commSq_r ≤ (q_r + q_r⁻¹)² M2_r ‖O‖²`
    yields the exact temperature-uniform, `c_min`-free, `λ_min(σ)`-free linearized RIP-U bound:
    `(1/2) ∑_r (γ_r q_r²) commSq_r ≤ (1/2) ∑_r (1 + q_r²)² g_r M2_r f ‖O‖² ≤ 2 (∑_r g_r M2_r) f ‖O‖²`. -/
theorem linearized_ripu_temperature_uniform_bound {m : Nat}
    (q γ g M2 commSq : Fin m → RatQ) (f normSq : RatQ)
    (hq_pos : ∀ r, 0 < q r) (hq_le : ∀ r, q r ≤ 1)
    (hγ_nn : ∀ r, 0 ≤ γ r) (hγ_env : ∀ r, γ r ≤ g r * f)
    (hg_nn : ∀ r, 0 ≤ g r) (hM_nn : ∀ r, 0 ≤ M2 r)
    (hf_nn : 0 ≤ f) (hn_nn : 0 ≤ normSq)
    (hcomm : ∀ r, commSq r ≤ (q r + RatQ.inv (q r)) * (q r + RatQ.inv (q r)) * M2 r * normSq) :
    let half := RatQ.mk 1 2 (by omega)
    half * finSumQ m (fun r => (γ r * (q r * q r)) * commSq r) ≤
      half * finSumQ m (fun r => ((1 + q r * q r) * (1 + q r * q r)) * (g r * M2 r) * f * normSq) ∧
    half * finSumQ m (fun r => ((1 + q r * q r) * (1 + q r * q r)) * (g r * M2 r) * f * normSq) ≤
      (2 * finSumQ m (fun r => g r * M2 r)) * f * normSq := by
  intro half
  have hhalf_nn : 0 ≤ half := by show (0 : Int) * 2 ≤ 1 * 1; omega
  have hhalf4 : half * 4 = 2 := RatQ.eq_mk (by show (1 * 4) * 1 = 2 * (2 * 1); omega)
  constructor
  · apply RatQ.mul_le_mul_of_nonneg_left _ hhalf_nn
    refine finSumQ_le_finSumQ (fun r => ?_)
    have hcoeff_nn : 0 ≤ γ r * (q r * q r) := RatQ.mul_nonneg (hγ_nn r) (RatQ.sq_nonneg (q r))
    have s1 := RatQ.mul_le_mul_of_nonneg_left (hcomm r) hcoeff_nn
    have hcancel := RatQ.boltzmann_commutator_cancellation (hq_pos r).2.symm
    have hrearr : (γ r * (q r * q r)) * ((q r + RatQ.inv (q r)) * (q r + RatQ.inv (q r)) * M2 r * normSq) =
                  ((1 + q r * q r) * (1 + q r * q r)) * (γ r * (M2 r * normSq)) := by
      let a := q r + RatQ.inv (q r)
      change (γ r * (q r * q r)) * (a * a * M2 r * normSq) =
             ((1 + q r * q r) * (1 + q r * q r)) * (γ r * (M2 r * normSq))
      calc (γ r * (q r * q r)) * (a * a * M2 r * normSq)
          = (a * a * (q r * q r)) * (γ r * (M2 r * normSq)) := by ac_rfl
        _ = ((1 + q r * q r) * (1 + q r * q r)) * (γ r * (M2 r * normSq)) := by rw [hcancel]
    rw [hrearr] at s1
    have hMn_nn : 0 ≤ M2 r * normSq := RatQ.mul_nonneg (hM_nn r) hn_nn
    have hpre_nn : 0 ≤ (1 + q r * q r) * (1 + q r * q r) := RatQ.sq_nonneg (1 + q r * q r)
    have s2 : γ r * (M2 r * normSq) ≤ (g r * f) * (M2 r * normSq) :=
      RatQ.mul_le_mul_of_nonneg_right (hγ_env r) hMn_nn
    have s3 := RatQ.mul_le_mul_of_nonneg_left s2 hpre_nn
    have hrearr2 : ((1 + q r * q r) * (1 + q r * q r)) * ((g r * f) * (M2 r * normSq)) =
                   ((1 + q r * q r) * (1 + q r * q r)) * (g r * M2 r) * f * normSq := by
      rw [RatQ.mul_assoc ((1 + q r * q r) * (1 + q r * q r)) (g r * M2 r) f,
          RatQ.mul_assoc ((1 + q r * q r) * (1 + q r * q r)) ((g r * M2 r) * f) normSq]
      congr 1
      rw [RatQ.mul_assoc (g r) f (M2 r * normSq), ← RatQ.mul_assoc f (M2 r) normSq,
          RatQ.mul_comm f (M2 r), RatQ.mul_assoc (M2 r) f normSq, ← RatQ.mul_assoc (g r) (M2 r),
          ← RatQ.mul_assoc (g r * M2 r) f normSq]
    rw [hrearr2] at s3
    exact RatQ.le_trans s1 s3
  · have hbound : finSumQ m (fun r => ((1 + q r * q r) * (1 + q r * q r)) * (g r * M2 r) * f * normSq) ≤
                  finSumQ m (fun r => 4 * (g r * M2 r) * f * normSq) := by
      refine finSumQ_le_finSumQ (fun r => ?_)
      have h4 := RatQ.boltzmann_prefactor_le_four (hq_pos r).1 (hq_le r)
      have h1 := RatQ.mul_le_mul_of_nonneg_right h4 (RatQ.mul_nonneg (hg_nn r) (hM_nn r))
      have h2 := RatQ.mul_le_mul_of_nonneg_right h1 hf_nn
      exact RatQ.mul_le_mul_of_nonneg_right h2 hn_nn
    have hfactor : finSumQ m (fun r => 4 * (g r * M2 r) * f * normSq) =
                   4 * (finSumQ m (fun r => g r * M2 r)) * f * normSq := by
      rw [finSumQ_mul_right, finSumQ_mul_right, finSumQ_mul_left]
    rw [hfactor] at hbound
    have hmul := RatQ.mul_le_mul_of_nonneg_left hbound hhalf_nn
    have hlhs : half * (4 * finSumQ m (fun r => g r * M2 r) * f * normSq) =
                (2 * finSumQ m (fun r => g r * M2 r)) * f * normSq := by
      rw [← RatQ.mul_assoc half (4 * finSumQ m (fun r => g r * M2 r) * f) normSq,
          ← RatQ.mul_assoc half (4 * finSumQ m (fun r => g r * M2 r)) f,
          ← RatQ.mul_assoc half 4 (finSumQ m (fun r => g r * M2 r)), hhalf4]
    rw [hlhs] at hmul
    exact hmul

/-! ### Exact Qutrit Directionality Separation & Dark-Subspace Witnesses (Theorem 4.4) -/

def qutritS0 (η : RatQ) : CMat 3 :=
  mDiagQ (fun i => if i.val = 0 then 0 else if i.val = 1 then η else 1)

def matUnit3 (a b : Fin 3) : CMat 3 := fun i j => if i = a ∧ j = b then 1 else 0

/-- **Audit Theorem 23 (`qutrit_directionality_exact_ratio`).**
    On the 3-level `ω = 0` model `S(0) = diag(0, η, 1)` with uniform `s = (1, 1, 1)` and `γ > 0`,
    `E_σ^{(0)}(E_{01}) = (γ/2) η²` and `E_σ^{(0)}(E_{02}) = γ/2`, giving exact ratio `η²`. -/
theorem qutrit_directionality_exact_ratio (γ η : RatQ) (hγ : 0 < γ) :
    let s : Fin 3 → RatQ := fun _ => 1
    let E01 := matUnit3 ⟨0, by omega⟩ ⟨1, by omega⟩
    let E02 := matUnit3 ⟨0, by omega⟩ ⟨2, by omega⟩
    let half := RatQ.mk 1 2 (by omega)
    (half * γ * kmsNormSq s (mComm (qutritS0 η) E01)) = half * γ * (η * η) ∧
    (half * γ * kmsNormSq s (mComm (qutritS0 η) E02)) = half * γ ∧
    (half * γ * kmsNormSq s (mComm (qutritS0 η) E01)) /
      (half * γ * kmsNormSq s (mComm (qutritS0 η) E02)) = η * η := by
  intro s E01 E02 half
  have hfin3 : ∀ (f : Fin 3 → RatQ), finSumQ 3 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
    intro f; simp only [finSumQ, RatQ.zero_add]; rfl
  have hcomm_unit : ∀ (v : Fin 3 → RatQ) (a b : Fin 3),
      kmsNormSq s (mComm (mDiagQ v) (matUnit3 a b)) = (v a - v b) * (v a - v b) := by
    intro v a b
    rw [kmsNormSq_eq_doubleSum]
    have hentry : ∀ i j, (s i * s j) * ComplexQ.normSq (mComm (mDiagQ v) (matUnit3 a b) i j) =
        if i = a ∧ j = b then (v a - v b) * (v a - v b) else 0 := by
      intro i j
      unfold mComm mSub; rw [mMul_diagQ_left, mMul_diagQ_right]; unfold matUnit3 s
      by_cases h : i = a ∧ j = b
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, RatQ.one_mul, ComplexQ.mul_one, ComplexQ.one_mul]
        rw [← ComplexQ.ofRat_sub]
        show (v i - v j) * (v i - v j) + 0 * 0 = (v i - v j) * (v i - v j)
        rw [RatQ.zero_mul, RatQ.add_zero]
      · simp only [h, ↓reduceIte, ComplexQ.mul_zero, ComplexQ.zero_mul]
        have h0 : (0 : ComplexQ) - 0 = 0 := by rw [ComplexQ.sub_eq_add_neg, ComplexQ.neg_zero, ComplexQ.add_zero]
        rw [h0, (ComplexQ.normSq_eq_zero_iff 0).mpr rfl, RatQ.mul_zero]
    rw [finSumQ_congr (fun i => finSumQ_congr (fun j => hentry i j))]
    rw [hfin3]; simp only [hfin3]
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [RatQ.zero_add, RatQ.add_zero]
  have h1 : kmsNormSq s (mComm (qutritS0 η) E01) = η * η := by
    unfold qutritS0 E01; rw [hcomm_unit]
    simp only [↓reduceIte, Nat.one_ne_zero, RatQ.sub_eq_add_neg, RatQ.zero_add, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
  have h2 : kmsNormSq s (mComm (qutritS0 η) E02) = 1 := by
    unfold qutritS0 E02; rw [hcomm_unit]
    apply RatQ.eq_mk; decide
  have hhalf_pos : 0 < half := ⟨by show (0 : Int) * 2 ≤ 1 * 1; omega, fun h => by
    have := Quotient.exact h; unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at this; simp at this⟩
  have hhg : 0 < half * γ := RatQ.mul_pos hhalf_pos hγ
  refine ⟨by rw [h1], by rw [h2, RatQ.mul_one], ?_⟩
  rw [h1, h2, RatQ.mul_one, RatQ.mul_comm (half * γ) (η * η), RatQ.mul_div_cancel hhg.2.symm]

/-- **Audit Theorem 24 (`qutrit_directionality_eta_1_32_lt_1e3`).**
    At `η = 1/32`, `η² = 1/1024 < 1/1000` (exact rational witness of `κ_↓ < 10^{-3} κ_↑`). -/
theorem qutrit_directionality_eta_1_32_lt_1e3 :
    let η := RatQ.mk 1 32 (by omega)
    η * η = RatQ.mk 1 1024 (by omega) ∧ η * η < RatQ.mk 1 1000 (by omega) := by
  intro η
  have hsq : η * η = RatQ.mk 1 1024 (by omega) := RatQ.eq_mk (by show (1 * 1) * 1024 = 1 * (32 * 32); omega)
  refine ⟨hsq, ?_⟩
  rw [hsq]
  refine ⟨by show (1 : Int) * 1000 ≤ 1 * 1024; omega, fun h => ?_⟩
  have := Quotient.exact h; unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at this; simp at this

/-- **Audit Theorem 25 (`qutrit_dark_subspace_kappa_down_zero`).**
    At `η = 0`, `S(0) = diag(0, 0, 1)`: `E_σ^{(0)}(E_{01}) = 0` while `‖E_{01}‖_{2,σ}² = 1 > 0`
    and `E_σ^{(0)}(E_{02}) = γ/2 > 0`, proving `κ_↓ = 0 < κ_↑` (dark-coherence subspace witness). -/
theorem qutrit_dark_subspace_kappa_down_zero (γ : RatQ) (hγ : 0 < γ) :
    let s : Fin 3 → RatQ := fun _ => 1
    let E01 := matUnit3 ⟨0, by omega⟩ ⟨1, by omega⟩
    let E02 := matUnit3 ⟨0, by omega⟩ ⟨2, by omega⟩
    let half := RatQ.mk 1 2 (by omega)
    (half * γ * kmsNormSq s (mComm (qutritS0 0) E01)) = 0 ∧
    kmsNormSq s E01 = 1 ∧
    0 < (half * γ * kmsNormSq s (mComm (qutritS0 0) E02)) := by
  intro s E01 E02 half
  have hrat := qutrit_directionality_exact_ratio γ 0 hγ
  have h0 : half * γ * kmsNormSq s (mComm (qutritS0 0) E01) = 0 := by
    rw [hrat.1, RatQ.zero_mul, RatQ.mul_zero]
  have hnorm : kmsNormSq s E01 = 1 := by
    rw [kmsNormSq_eq_doubleSum]; unfold E01 matUnit3 s
    apply RatQ.eq_mk; decide
  have hhalf_pos : 0 < half := ⟨by show (0 : Int) * 2 ≤ 1 * 1; omega, fun h => by
    have := Quotient.exact h; unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at this; simp at this⟩
  have hpos : 0 < half * γ * kmsNormSq s (mComm (qutritS0 0) E02) := by
    rw [hrat.2.1]; exact RatQ.mul_pos hhalf_pos hγ
  exact ⟨h0, hnorm, hpos⟩

/-! ## Part 6: Multi-Channel `ω = 0` Identity, Non-Hermitian Refutation, KMS Pairing & Exact `sech` Law (Section 5) -/

/-- **Audit Theorem 26 (`omega0_commutes_with_s`).**
    If `S ∈ InBohrSector E 0` and `s = σ^{1/2}` is constant on energy eigenspaces
    (`E i = E j → s i = s j`), then `S s = s S`. -/
theorem omega0_commutes_with_s {d : Nat} (E s : Fin d → RatQ) (S : CMat d)
    (hS : InBohrSector E 0 S) (hsE : ∀ i j, E i = E j → s i = s j) :
    mMul S (mDiagQ s) = mMul (mDiagQ s) S := by
  rw [mMul_diagQ_left, mMul_diagQ_right]
  funext i j
  open Classical in
  by_cases h0 : S i j = 0
  · rw [h0, ComplexQ.zero_mul, ComplexQ.mul_zero]
  · have hE : E j - E i = 0 := hS i j h0
    have hEeq : E i = E j := by
      have := congrArg (fun t => t + E i) hE
      have hsub : (E j - E i) + E i = E j := by
        show (E j + (-E i)) + E i = E j; rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
      rw [hsub, RatQ.zero_add] at this; exact this.symm
    rw [hsE i j hEeq, ComplexQ.mul_comm]

/-- Complex-level algebraic core: for Hermitian `S = S†` commuting with `s`,
    `⟨[S, O], [S, O]⟩_σ = -2 ⟨O, D_S^♯(O)⟩_σ` over `CMat d`. -/
private theorem omega0_comm_inner_eq {d : Nat} (s : Fin d → RatQ) (S O : CMat d)
    (hSh : mDag S = S) (hSc : mMul S (mDiagQ s) = mMul (mDiagQ s) S) :
    kmsInner s (mComm S O) (mComm S O) =
      ComplexQ.ofRat (-2) * kmsInner s O (gklsHeis S O) := by
  let sd := mDiagQ s
  let S2 := mMul S S
  have h1 : mDag (mComm S O) = mSub (mMul (mDag O) S) (mMul S (mDag O)) := by
    unfold mComm; rw [mDag_sub, mDag_mul, mDag_mul, hSh]
  -- Expand LHS: Tr(sd (O† S - S O†) sd (S O - O S))
  have hL : kmsInner s (mComm S O) (mComm S O) =
      mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S2 O)))) -
      mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S (mMul O S))))) -
      mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S (mMul O S))))) +
      mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O S2)))) := by
    unfold kmsInner mComm
    change mTrace (mMul sd (mMul (mDag (mComm S O)) (mMul sd (mSub (mMul S O) (mMul O S))))) = _
    rw [h1, mMul_sub_left sd (mMul S O) (mMul O S),
        mMul_sub_right (mMul (mDag O) S) (mMul S (mDag O)),
        mMul_sub_left (mMul (mDag O) S), mMul_sub_left (mMul S (mDag O)),
        mMul_sub_left sd, mMul_sub_left sd, mMul_sub_left sd,
        mTrace_sub, mTrace_sub, mTrace_sub]
    -- Simplify the 4 trace terms using `S sd = sd S` and cyclic trace `Tr(AB) = Tr(BA)`.
    have t1 : mTrace (mMul sd (mMul (mMul (mDag O) S) (mMul sd (mMul S O)))) =
              mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S2 O)))) := by
      congr 1
      calc mMul sd (mMul (mMul (mDag O) S) (mMul sd (mMul S O)))
          = mMul sd (mMul (mDag O) (mMul (mMul S sd) (mMul S O))) := by rw [mMul_assoc (mDag O) S, ← mMul_assoc S sd]
        _ = mMul sd (mMul (mDag O) (mMul (mMul sd S) (mMul S O))) := by rw [hSc]
        _ = mMul sd (mMul (mDag O) (mMul sd (mMul S2 O))) := by rw [mMul_assoc sd S, ← mMul_assoc S S O]
    have t2 : mTrace (mMul sd (mMul (mMul (mDag O) S) (mMul sd (mMul O S)))) =
              mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S (mMul O S))))) := by
      congr 1
      calc mMul sd (mMul (mMul (mDag O) S) (mMul sd (mMul O S)))
          = mMul sd (mMul (mDag O) (mMul (mMul S sd) (mMul O S))) := by rw [mMul_assoc (mDag O) S, ← mMul_assoc S sd]
        _ = mMul sd (mMul (mDag O) (mMul (mMul sd S) (mMul O S))) := by rw [hSc]
        _ = mMul sd (mMul (mDag O) (mMul sd (mMul S (mMul O S)))) := by rw [mMul_assoc sd S]
    have t3 : mTrace (mMul sd (mMul (mMul S (mDag O)) (mMul sd (mMul S O)))) =
              mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S (mMul O S))))) := by
      calc mTrace (mMul sd (mMul (mMul S (mDag O)) (mMul sd (mMul S O))))
          = mTrace (mMul (mMul sd S) (mMul (mDag O) (mMul sd (mMul S O)))) := by
              rw [mMul_assoc S (mDag O), ← mMul_assoc sd S]
        _ = mTrace (mMul (mMul S sd) (mMul (mDag O) (mMul sd (mMul S O)))) := by rw [← hSc]
        _ = mTrace (mMul S (mMul sd (mMul (mDag O) (mMul sd (mMul S O))))) := by rw [mMul_assoc S sd]
        _ = mTrace (mMul (mMul sd (mMul (mDag O) (mMul sd (mMul S O)))) S) := mTrace_mul_comm ..
        _ = mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S (mMul O S))))) := by
              rw [mMul_assoc sd, mMul_assoc (mDag O), mMul_assoc sd, mMul_assoc S O S]
    have t4 : mTrace (mMul sd (mMul (mMul S (mDag O)) (mMul sd (mMul O S)))) =
              mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O S2)))) := by
      calc mTrace (mMul sd (mMul (mMul S (mDag O)) (mMul sd (mMul O S))))
          = mTrace (mMul (mMul sd S) (mMul (mDag O) (mMul sd (mMul O S)))) := by
              rw [mMul_assoc S (mDag O), ← mMul_assoc sd S]
        _ = mTrace (mMul (mMul S sd) (mMul (mDag O) (mMul sd (mMul O S)))) := by rw [← hSc]
        _ = mTrace (mMul S (mMul sd (mMul (mDag O) (mMul sd (mMul O S))))) := by rw [mMul_assoc S sd]
        _ = mTrace (mMul (mMul sd (mMul (mDag O) (mMul sd (mMul O S)))) S) := mTrace_mul_comm ..
        _ = mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O S2)))) := by
              rw [mMul_assoc sd, mMul_assoc (mDag O), mMul_assoc sd, mMul_assoc O S S]
    rw [t1, t2, t3, t4]
    let A := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S2 O))))
    let B := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S (mMul O S)))))
    let C := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O S2))))
    change (A + -B) + -(B + -C) = ((A + -B) + -B) + C
    rw [ComplexQ.neg_add, ComplexQ.neg_neg]; ac_rfl
  -- Expand RHS: -2 * Tr(sd O† sd (S O S - (1/2)(S² O + O S²)))
  have hR : ComplexQ.ofRat (-2) * kmsInner s O (gklsHeis S O) =
      mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S2 O)))) -
      mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S (mMul O S))))) -
      mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S (mMul O S))))) +
      mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O S2)))) := by
    unfold kmsInner gklsHeis
    rw [hSh]
    change ComplexQ.ofRat (-2) * mTrace (mMul sd (mMul (mDag O) (mMul sd
      (mSub (mMul (mMul S O) S) (mSmulQ (RatQ.mk 1 2 (by omega)) (mAdd (mMul S2 O) (mMul O S2))))))) = _
    rw [mMul_assoc S O S, mMul_sub_left sd, mMul_sub_left (mDag O), mMul_sub_left sd, mTrace_sub,
        mMul_smulQ_right sd, mMul_smulQ_right (mDag O), mMul_smulQ_right sd, mTrace_smulQ,
        mMul_add_left sd, mMul_add_left (mDag O), mMul_add_left sd, mTrace_add]
    let A := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S2 O))))
    let B := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul S (mMul O S)))))
    let C := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O S2))))
    change ComplexQ.ofRat (-2) * (B + -(ComplexQ.ofRat (RatQ.mk 1 2 (by omega)) * (A + C))) =
         ((A + -B) + -B) + C
    rw [ComplexQ.left_distrib, ComplexQ.mul_neg, ← ComplexQ.mul_assoc, ← ComplexQ.ofRat_mul]
    have hm2h : (-2 : RatQ) * RatQ.mk 1 2 (by omega) = -1 := RatQ.eq_mk (by show ((-2) * 1) * 1 = (-1) * (1 * 2); omega)
    rw [hm2h]
    have hneg1 : -(ComplexQ.ofRat (-1) * (A + C)) = A + C := by
      have h1 : ComplexQ.ofRat (-1) = -(1 : ComplexQ) := by ext; rfl; exact RatQ.neg_zero.symm
      rw [h1, ComplexQ.neg_mul, ComplexQ.one_mul, ComplexQ.neg_neg]
    have hm2 : ComplexQ.ofRat (-2) * B = (-B) + (-B) := by
      have h1 : (-2 : RatQ) = (-1 : RatQ) + (-1 : RatQ) := RatQ.eq_mk (by show (-2) * (1 * 1) = ((-1) * 1 + (-1) * 1) * 1; omega)
      rw [h1, ComplexQ.ofRat_add, ComplexQ.right_distrib]
      have hn1 : ComplexQ.ofRat (-1) = -(1 : ComplexQ) := by ext; rfl; exact RatQ.neg_zero.symm
      rw [hn1, ComplexQ.neg_mul, ComplexQ.one_mul]
    rw [hneg1, hm2]
    rw [ComplexQ.add_comm ((-B) + (-B)) (A + C), ComplexQ.add_assoc A C ((-B) + (-B)),
        ComplexQ.add_comm C ((-B) + (-B)), ← ComplexQ.add_assoc A ((-B) + (-B)) C,
        ← ComplexQ.add_assoc A (-B) (-B)]
  rw [hL, hR]

/-- **Audit Theorem 27 (`omega0_single_channel_dirichlet_identity`).**
    For ANY `d`, ANY Hermitian `S(0) = S(0)†` commuting with `σ^{1/2}`, ANY rate `γ`, and
    ANY complex observable `O ∈ M_d(ℚ[i])`: `E_σ^{(0)}(O) = (γ/2) ‖[S(0), O]‖_{2,σ}²`. -/
theorem omega0_single_channel_dirichlet_identity {d : Nat} (s : Fin d → RatQ) (γ : RatQ) (S O : CMat d)
    (hSh : mDag S = S) (hSc : mMul S (mDiagQ s) = mMul (mDiagQ s) S) :
    dirichletSingle s γ S O = (γ / 2) * kmsNormSq s (mComm S O) := by
  unfold dirichletSingle kmsNormSq kmsInner
  rw [mMul_smulQ_right (mDiagQ s) γ, mMul_smulQ_right (mDag O) γ, mMul_smulQ_right (mDiagQ s) γ,
      mTrace_smulQ, ComplexQ.re_ofRat_mul]
  have hc := congrArg ComplexQ.re (omega0_comm_inner_eq s S O hSh hSc)
  rw [ComplexQ.re_ofRat_mul] at hc
  unfold kmsInner at hc
  let x := (mTrace (mMul (mDiagQ s) (mMul (mDag O) (mMul (mDiagQ s) (gklsHeis S O))))).re
  change -(γ * x) = (γ / 2) * (mTrace (mMul (mDiagQ s) (mMul (mDag (mComm S O)) (mMul (mDiagQ s) (mComm S O))))).re
  rw [hc]
  have h2ne : (2 : RatQ) ≠ 0 := (RatQ.pos_of_nat (n := 2) (by omega)).2.symm
  change -(γ * x) = (γ * RatQ.inv 2) * ((-2) * x)
  have hhalf : RatQ.inv 2 * (-2 : RatQ) = -1 := by
    rw [RatQ.mul_comm, show (-2 : RatQ) = -(2 : RatQ) from rfl, RatQ.neg_mul, RatQ.mul_inv_cancel h2ne]
  calc -(γ * x) = (-1) * (γ * x) := by rw [show (-1 : RatQ) = -(1 : RatQ) from rfl, RatQ.neg_mul, RatQ.one_mul]
    _ = (RatQ.inv 2 * (-2 : RatQ)) * (γ * x) := by rw [hhalf]
    _ = (γ * RatQ.inv 2) * ((-2) * x) := by ac_rfl

/-- **Audit Theorem 28 (`kms_omega0_matrix_real_symmetric`).**
    Hermiticity `Γ† = Γ` plus KMS detailed balance at `ω = 0` (`Γᵀ = Γ`) forces `Γ(0)` to be
    strictly real symmetric: `Im Γ_{ab} = 0` and `Re Γ_{ab} = Re Γ_{ba}`. -/
theorem kms_omega0_matrix_real_symmetric {m : Nat} (Γ : CMat m)
    (hHerm : mDag Γ = Γ) (hKMS : ∀ a b, Γ b a = Γ a b) :
    (∀ a b, (Γ a b).im = 0) ∧ (∀ a b, (Γ a b).re = (Γ b a).re) := by
  constructor
  · intro a b
    have h1 : ComplexQ.conj (Γ b a) = Γ a b := congrFun (congrFun hHerm a) b
    rw [hKMS a b] at h1
    have him : -(Γ a b).im = (Γ a b).im := congrArg ComplexQ.im h1
    have h2 : (2 : RatQ) * (Γ a b).im = 0 := by
      have hsum := congrArg (fun t => t + (Γ a b).im) him
      rw [RatQ.neg_add_cancel] at hsum
      have h11 : (2 : RatQ) = 1 + 1 := RatQ.eq_mk (by show 2 * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
      rw [h11, RatQ.right_distrib, RatQ.one_mul]; exact hsum.symm
    have hm := congrArg (fun t => RatQ.inv 2 * t) h2
    have h2ne : (2 : RatQ) ≠ 0 := (RatQ.pos_of_nat (n := 2) (by omega)).2.symm
    rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel h2ne, RatQ.one_mul, RatQ.mul_zero] at hm
    exact hm
  · intro a b; rw [hKMS a b]

/-- **Audit Theorem 29 (`omega0_multichannel_dirichlet_identity`).**
    For arbitrary `m` real-symmetric PSD eigen-channels `(μ_r, K_r)` with Hermitian `K_r`
    commuting with `σ^{1/2}`, the multi-channel `ω = 0` Dirichlet form equals
    `(1/2) ∑_r μ_r ‖[K_r, O]‖_{2,σ}²` (and is `≥ 0` whenever `μ_r ≥ 0`, `s_i ≥ 0`). -/
theorem omega0_multichannel_dirichlet_identity {d m : Nat} (s : Fin d → RatQ)
    (μ : Fin m → RatQ) (K : Fin m → CMat d) (O : CMat d)
    (hKh : ∀ r, mDag (K r) = K r)
    (hKc : ∀ r, mMul (K r) (mDiagQ s) = mMul (mDiagQ s) (K r)) :
    finSumQ m (fun r => dirichletSingle s (μ r) (K r) O) =
      (RatQ.mk 1 2 (by omega)) * finSumQ m (fun r => μ r * kmsNormSq s (mComm (K r) O)) ∧
    ((∀ i, 0 ≤ s i) → (∀ r, 0 ≤ μ r) →
      0 ≤ finSumQ m (fun r => dirichletSingle s (μ r) (K r) O)) := by
  have heq : finSumQ m (fun r => dirichletSingle s (μ r) (K r) O) =
      (RatQ.mk 1 2 (by omega)) * finSumQ m (fun r => μ r * kmsNormSq s (mComm (K r) O)) := by
    rw [← finSumQ_mul_left]
    apply finSumQ_congr; intro r
    rw [omega0_single_channel_dirichlet_identity s (μ r) (K r) O (hKh r) (hKc r)]
    show (μ r * RatQ.inv 2) * kmsNormSq s (mComm (K r) O) =
         RatQ.mk 1 2 (by omega) * (μ r * kmsNormSq s (mComm (K r) O))
    have hinv2 : RatQ.inv 2 = RatQ.mk 1 2 (by omega) := by
      have h2ne : (2 : RatQ) ≠ 0 := (RatQ.pos_of_nat (n := 2) (by omega)).2.symm
      have hm : (2 : RatQ) * RatQ.mk 1 2 (by omega) = 1 := RatQ.eq_mk (by show (2 * 1) * 1 = 1 * (1 * 2); omega)
      have h := congrArg (fun t => RatQ.inv 2 * t) hm
      rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel h2ne, RatQ.one_mul, RatQ.mul_one] at h
      exact h.symm
    rw [hinv2, RatQ.mul_comm (μ r) (RatQ.mk 1 2 (by omega)), RatQ.mul_assoc]
  refine ⟨heq, fun hs hμ => ?_⟩
  rw [heq]
  have hhalf : (0 : RatQ) ≤ RatQ.mk 1 2 (by omega) := by show (0 : Int) * 2 ≤ 1 * 1; omega
  exact RatQ.mul_nonneg hhalf (finSumQ_nonneg (fun r => RatQ.mul_nonneg (hμ r) (kmsNormSq_nonneg hs _)))

/-! ### Refutation of v1 Appendix A Non-Hermitian Claim, Complex Non-KMS Counterexample & Paired Recovery -/

def obsProj0 : CMat 2 := fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
def halfId2 : CMat 2 := mDiagQ (fun _ => RatQ.mk 1 2 (by omega))

/-- **Audit Theorem 30 (`omega0_nonhermitian_refutes_v1_appendixA`).**
    On `d = 2` degenerate `H = 0` (`σ = (1/2)I`, unnormalized `s = (1, 1)`), unpaired nilpotent
    `A = |0⟩⟨1|` commutes with `H` and `s`, yet for `O = |0⟩⟨0|`:
    (1) `E_{I, A}(O) = 0 ≠ 1/2 = (1/2) ‖[A, O]‖_I²` (i.e. `0 ≠ 1/4` at `σ = I/2`),
    (2) `D_A(σ)_{00} = 1/2 ≠ 0` (violating Gibbs stationarity!).
    Refutes Version 1 Appendix A's claim about general non-Hermitian `S(0)`. -/
theorem omega0_nonhermitian_refutes_v1_appendixA :
    let s : Fin 2 → RatQ := fun _ => 1
    dirichletSingle s 1 qubitLower obsProj0 = 0 ∧
    ((RatQ.mk 1 2 (by omega)) * kmsNormSq s (mComm qubitLower obsProj0)) = RatQ.mk 1 2 (by omega) ∧
    dirichletSingle s 1 qubitLower obsProj0 ≠ (RatQ.mk 1 2 (by omega)) * kmsNormSq s (mComm qubitLower obsProj0) ∧
    (gklsDiss qubitLower halfId2 ⟨0, by omega⟩ ⟨0, by omega⟩).re = RatQ.mk 1 2 (by omega) := by
  intro s
  have hLtL : mMul (mDag qubitLower) qubitLower = mDiagQ (fun i => if i.val = 0 then 0 else 1) := by
    funext i j; unfold mMul mDag qubitLower mDiagQ; rw [finSumC_2]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      ext <;> (apply RatQ.eq_mk; decide)
  have hLO : mMul (mMul (mDag qubitLower) obsProj0) qubitLower = mDiagQ (fun i => if i.val = 0 then 0 else 1) := by
    funext i j; unfold mMul mDag qubitLower obsProj0 mDiagQ; rw [finSumC_2]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      simp only [finSumC_2]
      ext <;> (apply RatQ.eq_mk; decide)
  have h_heis : gklsHeis qubitLower obsProj0 = mDiagQ (fun i => if i.val = 0 then 0 else 1) := by
    have hO_diag : obsProj0 = mDiagQ (fun i => if i.val = 0 then 1 else 0) := by
      funext i j; unfold obsProj0 mDiagQ
      match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
    dsimp only [gklsHeis]; rw [hLtL, hLO, hO_diag, mDiagQ_mul_diagQ, mDiagQ_mul_diagQ]
    funext i j; unfold mSub mSmulQ mAdd mDiagQ
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      ext <;> (apply RatQ.eq_mk; decide)
  have h_comm : mComm qubitLower obsProj0 = fun i j => if i.val = 0 ∧ j.val = 1 then -1 else 0 := by
    funext i j; unfold mComm qubitLower obsProj0 mSub mMul; rw [finSumC_2, finSumC_2]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      ext <;> (apply RatQ.eq_mk; decide)
  have hE : dirichletSingle s 1 qubitLower obsProj0 = 0 := by
    unfold dirichletSingle; rw [h_heis, kmsInner_eq_doubleSum]
    unfold obsProj0 mSmulQ mDiagQ s; rw [finSumC_2, finSumC_2, finSumC_2]
    apply RatQ.eq_mk; decide
  have hC : (RatQ.mk 1 2 (by omega)) * kmsNormSq s (mComm qubitLower obsProj0) = RatQ.mk 1 2 (by omega) := by
    rw [h_comm, kmsNormSq_eq_doubleSum]; unfold s; rw [finSumQ_2, finSumQ_2, finSumQ_2]
    apply RatQ.eq_mk; decide
  have hS : (gklsDiss qubitLower halfId2 ⟨0, by omega⟩ ⟨0, by omega⟩).re = RatQ.mk 1 2 (by omega) := by
    have hh : halfId2 = mDiagQ (fun i : Fin 2 => if i.val = 0 then RatQ.mk 1 2 (by omega) else RatQ.mk 1 2 (by omega)) := by
      funext i j; unfold halfId2 mDiagQ; by_cases h : i = j <;> simp [h]
    rw [hh, gklsDiss_qubitLower_diag]; rfl
  refine ⟨hE, hC, ?_, hS⟩
  rw [hE, hC]; intro h
  have := Quotient.exact h; unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at this; simp at this

/-- **Audit Theorem 31 (`omega0_complex_nonkms_gamma_breaks_stationarity`).**
    For the complex Hermitian non-KMS rate matrix `Γ(0) = [[1, i], [-i, 1]] ⪰ 0` acting on
    `S_1 = σ_x, S_2 = σ_y`, the unique eigen-jump `K = σ_x + i σ_y = 2|0⟩⟨1|` breaks Gibbs
    stationarity at `σ = (1/2)I`: `(D_K(σ))_{00} = 2 ≠ 0`. -/
theorem omega0_complex_nonkms_gamma_breaks_stationarity :
    let K : CMat 2 := mSmulQ 2 qubitLower
    (gklsDiss K halfId2 ⟨0, by omega⟩ ⟨0, by omega⟩).re = 2 ∧
    gklsDiss K halfId2 ≠ mZero := by
  intro K
  have hscale : gklsDiss K halfId2 = mSmulQ 4 (gklsDiss qubitLower halfId2) := by
    have hdagK : mDag K = mSmulQ 2 (mDag qubitLower) := by
      funext i j; unfold K mDag mSmulQ; rw [ComplexQ.conj_mul, ComplexQ.conj_ofRat]
    have h1 : mMul (mMul K halfId2) (mDag K) = mSmulQ 4 (mMul (mMul qubitLower halfId2) (mDag qubitLower)) := by
      rw [hdagK]; unfold K
      rw [mMul_smulQ_left, mMul_smulQ_left, mMul_smulQ_right]
      funext i j; unfold mSmulQ
      rw [← ComplexQ.mul_assoc, ← ComplexQ.ofRat_mul]; congr 2
    have hLtL : mMul (mDag K) K = mSmulQ 4 (mMul (mDag qubitLower) qubitLower) := by
      rw [hdagK]; unfold K
      rw [mMul_smulQ_left, mMul_smulQ_right]
      funext i j; unfold mSmulQ
      rw [← ComplexQ.mul_assoc, ← ComplexQ.ofRat_mul]; congr 2
    dsimp only [gklsDiss]
    rw [h1, hLtL, mMul_smulQ_left, mMul_smulQ_right]
    funext i j; unfold mSub mSmulQ mAdd
    have hmul_c : ∀ (r : RatQ) (z w : ComplexQ),
        ComplexQ.ofRat r * (z - w) = ComplexQ.ofRat r * z - ComplexQ.ofRat r * w := by
      intro r z w; rw [ComplexQ.sub_eq_add_neg, ComplexQ.sub_eq_add_neg, ComplexQ.left_distrib, ComplexQ.mul_neg]
    rw [← ComplexQ.left_distrib, ← ComplexQ.mul_assoc,
        ComplexQ.mul_comm (ComplexQ.ofRat (RatQ.mk 1 2 (by omega))) (ComplexQ.ofRat 4),
        ComplexQ.mul_assoc, ← hmul_c]
  have h00 : (gklsDiss K halfId2 ⟨0, by omega⟩ ⟨0, by omega⟩).re = 2 := by
    rw [hscale]
    have hh : halfId2 = mDiagQ (fun i : Fin 2 => if i.val = 0 then RatQ.mk 1 2 (by omega) else RatQ.mk 1 2 (by omega)) := by
      funext i j; unfold halfId2 mDiagQ; by_cases h : i = j <;> simp [h]
    rw [hh, gklsDiss_qubitLower_diag]; unfold mSmulQ mDiagQ
    apply RatQ.eq_mk; decide
  refine ⟨h00, fun hz => ?_⟩
  have hr : (gklsDiss K halfId2 ⟨0, by omega⟩ ⟨0, by omega⟩).re = 0 := by rw [hz]; rfl
  rw [h00] at hr
  have := Quotient.exact hr; unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at this; simp at this

/-- **Audit Theorem 32 (`omega0_paired_kms_nonhermitian_identity`).**
    Pairing ANY non-Hermitian `A` (with `[A, s] = 0` and `[A†, s] = 0`) with `A†` at equal rate `γ`
    restores both Gibbs stationarity `D_A(s²) + D_{A†}(s²) = 0` AND the exact symmetrized
    commutator identity `E_{σ, A+A†}(O) = (γ/2)(‖[A, O]‖_{2,σ}² + ‖[A†, O]‖_{2,σ}²)`. -/
theorem omega0_paired_kms_nonhermitian_identity {d : Nat} (s : Fin d → RatQ) (γ : RatQ) (A O : CMat d)
    (hAc : mMul A (mDiagQ s) = mMul (mDiagQ s) A)
    (hAdc : mMul (mDag A) (mDiagQ s) = mMul (mDiagQ s) (mDag A)) :
    let sig := mDiagQ (fun i => s i * s i)
    mAdd (gklsDiss A sig) (gklsDiss (mDag A) sig) = mZero ∧
    dirichletSingle s γ A O + dirichletSingle s γ (mDag A) O =
      (γ / 2) * (kmsNormSq s (mComm A O) + kmsNormSq s (mComm (mDag A) O)) := by
  intro sig
  let sd := mDiagQ s
  have hsig : sig = mMul sd sd := (mDiagQ_mul_diagQ s s).symm
  have hAsig : mMul A sig = mMul sig A := by
    rw [hsig, ← mMul_assoc A sd sd, hAc, mMul_assoc sd A sd, hAc, ← mMul_assoc sd sd A]
  have hAdsig : mMul (mDag A) sig = mMul sig (mDag A) := by
    rw [hsig, ← mMul_assoc (mDag A) sd sd, hAdc, mMul_assoc sd (mDag A) sd, hAdc, ← mMul_assoc sd sd (mDag A)]
  have hstat : mAdd (gklsDiss A sig) (gklsDiss (mDag A) sig) = mZero := by
    have hD1 : gklsDiss A sig = mSub (mMul (mMul A (mDag A)) sig) (mMul (mMul (mDag A) A) sig) := by
      unfold gklsDiss
      have t1 : mMul (mMul A sig) (mDag A) = mMul (mMul A (mDag A)) sig := by
        rw [mMul_assoc A sig (mDag A), ← hAdsig, ← mMul_assoc A (mDag A) sig]
      have t2 : mMul (mMul (mDag A) A) sig = mMul sig (mMul (mDag A) A) := by
        rw [mMul_assoc (mDag A) A sig, hAsig, ← mMul_assoc (mDag A) sig A, hAdsig, mMul_assoc sig (mDag A) A]
      funext i j; unfold mSub mSmulQ mAdd
      rw [t1, ← t2]
      let X := mMul (mMul A (mDag A)) sig i j
      let Y := mMul (mMul (mDag A) A) sig i j
      change X - ComplexQ.ofRat (RatQ.mk 1 2 (by omega)) * (Y + Y) = X - Y
      have hhalf2 : ComplexQ.ofRat (RatQ.mk 1 2 (by omega)) * (Y + Y) = Y := by
        have h2 : Y + Y = ComplexQ.ofRat 2 * Y := by
          have h11 : (2 : RatQ) = 1 + 1 := RatQ.eq_mk (by show 2 * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
          rw [h11, ComplexQ.ofRat_add, ComplexQ.right_distrib]
          show Y + Y = (1 : ComplexQ) * Y + (1 : ComplexQ) * Y
          rw [ComplexQ.one_mul]
        rw [h2, ← ComplexQ.mul_assoc, ← ComplexQ.ofRat_mul]
        have hm : RatQ.mk 1 2 (by omega) * 2 = 1 := RatQ.eq_mk (by show (1 * 2) * 1 = 1 * (2 * 1); omega)
        rw [hm]; exact ComplexQ.one_mul Y
      rw [hhalf2]
    have hD2 : gklsDiss (mDag A) sig = mSub (mMul (mMul (mDag A) A) sig) (mMul (mMul A (mDag A)) sig) := by
      unfold gklsDiss
      have t1 : mMul (mMul (mDag A) sig) (mDag (mDag A)) = mMul (mMul (mDag A) A) sig := by
        rw [mDag_dag, mMul_assoc (mDag A) sig A, ← hAsig, ← mMul_assoc (mDag A) A sig]
      have t2 : mMul (mMul (mDag (mDag A)) (mDag A)) sig = mMul sig (mMul (mDag (mDag A)) (mDag A)) := by
        rw [mDag_dag, mMul_assoc A (mDag A) sig, hAdsig, ← mMul_assoc A sig (mDag A), hAsig, mMul_assoc sig A (mDag A)]
      funext i j; unfold mSub mSmulQ mAdd
      rw [t1, ← t2, mDag_dag]
      let Y := mMul (mMul A (mDag A)) sig i j
      change mMul (mMul (mDag A) A) sig i j - ComplexQ.ofRat (RatQ.mk 1 2 (by omega)) * (Y + Y) =
             mMul (mMul (mDag A) A) sig i j - Y
      have hhalf2 : ComplexQ.ofRat (RatQ.mk 1 2 (by omega)) * (Y + Y) = Y := by
        have h2 : Y + Y = ComplexQ.ofRat 2 * Y := by
          have h11 : (2 : RatQ) = 1 + 1 := RatQ.eq_mk (by show 2 * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
          rw [h11, ComplexQ.ofRat_add, ComplexQ.right_distrib]
          show Y + Y = (1 : ComplexQ) * Y + (1 : ComplexQ) * Y
          rw [ComplexQ.one_mul]
        rw [h2, ← ComplexQ.mul_assoc, ← ComplexQ.ofRat_mul]
        have hm : RatQ.mk 1 2 (by omega) * 2 = 1 := RatQ.eq_mk (by show (1 * 2) * 1 = 1 * (2 * 1); omega)
        rw [hm]; exact ComplexQ.one_mul Y
      rw [hhalf2]
    rw [hD1, hD2]; funext i j; unfold mAdd mSub mZero
    let P := mMul (mMul A (mDag A)) sig i j
    let Q := mMul (mMul (mDag A) A) sig i j
    change (P + -Q) + (Q + -P) = 0
    rw [ComplexQ.add_assoc P (-Q), ← ComplexQ.add_assoc (-Q) Q (-P),
        ComplexQ.add_comm (-Q) Q, ComplexQ.add_neg_cancel, ComplexQ.zero_add, ComplexQ.add_neg_cancel]
  -- Now prove the exact paired commutator identity by expanding both kmsInner([A, O]) and kmsInner([A†, O]):
  have hcomm_sum :
      kmsInner s (mComm A O) (mComm A O) + kmsInner s (mComm (mDag A) O) (mComm (mDag A) O) =
      ComplexQ.ofRat (-2) * (kmsInner s O (gklsHeis A O) + kmsInner s O (gklsHeis (mDag A) O)) := by
    -- Helper expanding kmsInner s [X, O] [X, O] for any X commuting with sd (along with X†):
    have hexp : ∀ (X : CMat d), mMul X sd = mMul sd X → mMul (mDag X) sd = mMul sd (mDag X) →
        kmsInner s (mComm X O) (mComm X O) =
        mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mMul (mDag X) X) O)))) -
        mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mDag X) (mMul O X))))) -
        mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul X (mMul O (mDag X)))))) +
        mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O (mMul X (mDag X)))))) := by
      intro X hXc hXdc
      unfold kmsInner mComm
      rw [mDag_sub, mDag_mul, mDag_mul, mMul_sub_left sd (mMul X O) (mMul O X),
          mMul_sub_right (mMul (mDag O) (mDag X)) (mMul (mDag X) (mDag O)),
          mMul_sub_left (mMul (mDag O) (mDag X)), mMul_sub_left (mMul (mDag X) (mDag O)),
          mMul_sub_left sd, mMul_sub_left sd, mMul_sub_left sd,
          mTrace_sub, mTrace_sub, mTrace_sub]
      have t1 : mTrace (mMul sd (mMul (mMul (mDag O) (mDag X)) (mMul sd (mMul X O)))) =
                mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mMul (mDag X) X) O)))) := by
        congr 1
        calc mMul sd (mMul (mMul (mDag O) (mDag X)) (mMul sd (mMul X O)))
            = mMul sd (mMul (mDag O) (mMul (mMul (mDag X) sd) (mMul X O))) := by rw [mMul_assoc (mDag O) (mDag X), ← mMul_assoc (mDag X) sd]
          _ = mMul sd (mMul (mDag O) (mMul (mMul sd (mDag X)) (mMul X O))) := by rw [hXdc]
          _ = mMul sd (mMul (mDag O) (mMul sd (mMul (mMul (mDag X) X) O))) := by rw [mMul_assoc sd (mDag X), ← mMul_assoc (mDag X) X O]
      have t2 : mTrace (mMul sd (mMul (mMul (mDag O) (mDag X)) (mMul sd (mMul O X)))) =
                mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mDag X) (mMul O X))))) := by
        congr 1
        calc mMul sd (mMul (mMul (mDag O) (mDag X)) (mMul sd (mMul O X)))
            = mMul sd (mMul (mDag O) (mMul (mMul (mDag X) sd) (mMul O X))) := by rw [mMul_assoc (mDag O) (mDag X), ← mMul_assoc (mDag X) sd]
          _ = mMul sd (mMul (mDag O) (mMul (mMul sd (mDag X)) (mMul O X))) := by rw [hXdc]
          _ = mMul sd (mMul (mDag O) (mMul sd (mMul (mDag X) (mMul O X)))) := by rw [mMul_assoc sd (mDag X)]
      have t3 : mTrace (mMul sd (mMul (mMul (mDag X) (mDag O)) (mMul sd (mMul X O)))) =
                mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul X (mMul O (mDag X)))))) := by
        calc mTrace (mMul sd (mMul (mMul (mDag X) (mDag O)) (mMul sd (mMul X O))))
            = mTrace (mMul (mMul sd (mDag X)) (mMul (mDag O) (mMul sd (mMul X O)))) := by rw [mMul_assoc (mDag X) (mDag O), ← mMul_assoc sd (mDag X)]
          _ = mTrace (mMul (mMul (mDag X) sd) (mMul (mDag O) (mMul sd (mMul X O)))) := by rw [← hXdc]
          _ = mTrace (mMul (mDag X) (mMul sd (mMul (mDag O) (mMul sd (mMul X O))))) := by rw [mMul_assoc (mDag X) sd]
          _ = mTrace (mMul (mMul sd (mMul (mDag O) (mMul sd (mMul X O)))) (mDag X)) := mTrace_mul_comm ..
          _ = mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul X (mMul O (mDag X)))))) := by
                rw [mMul_assoc sd, mMul_assoc (mDag O), mMul_assoc sd, mMul_assoc X O (mDag X)]
      have t4 : mTrace (mMul sd (mMul (mMul (mDag X) (mDag O)) (mMul sd (mMul O X)))) =
                mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O (mMul X (mDag X)))))) := by
        calc mTrace (mMul sd (mMul (mMul (mDag X) (mDag O)) (mMul sd (mMul O X))))
            = mTrace (mMul (mMul sd (mDag X)) (mMul (mDag O) (mMul sd (mMul O X)))) := by rw [mMul_assoc (mDag X) (mDag O), ← mMul_assoc sd (mDag X)]
          _ = mTrace (mMul (mMul (mDag X) sd) (mMul (mDag O) (mMul sd (mMul O X)))) := by rw [← hXdc]
          _ = mTrace (mMul (mDag X) (mMul sd (mMul (mDag O) (mMul sd (mMul O X))))) := by rw [mMul_assoc (mDag X) sd]
          _ = mTrace (mMul (mMul sd (mMul (mDag O) (mMul sd (mMul O X)))) (mDag X)) := mTrace_mul_comm ..
          _ = mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O (mMul X (mDag X)))))) := by
                rw [mMul_assoc sd, mMul_assoc (mDag O), mMul_assoc sd, mMul_assoc O X (mDag X)]
      have _ := hXc
      rw [t1, t2, t3, t4]
      let T1 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mMul (mDag X) X) O))))
      let T2 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mDag X) (mMul O X)))))
      let T3 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul X (mMul O (mDag X))))))
      let T4 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O (mMul X (mDag X))))))
      change (T1 + -T2) + -(T3 + -T4) = ((T1 + -T2) + -T3) + T4
      rw [ComplexQ.neg_add, ComplexQ.neg_neg]; ac_rfl
    have hL1 := hexp A hAc hAdc
    have hL2 := hexp (mDag A) hAdc (by rw [mDag_dag]; exact hAc)
    rw [mDag_dag] at hL2
    -- Helper expanding -2 * kmsInner s O (gklsHeis X O):
    have hRexp : ∀ (X : CMat d),
        ComplexQ.ofRat (-2) * kmsInner s O (gklsHeis X O) =
        mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mMul (mDag X) X) O)))) +
        mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O (mMul (mDag X) X))))) -
        mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mDag X) (mMul O X))))) -
        mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mDag X) (mMul O X))))) := by
      intro X; unfold kmsInner gklsHeis
      rw [mMul_assoc (mDag X) O X, mMul_sub_left sd, mMul_sub_left (mDag O), mMul_sub_left sd, mTrace_sub,
          mMul_smulQ_right sd, mMul_smulQ_right (mDag O), mMul_smulQ_right sd, mTrace_smulQ,
          mMul_add_left sd, mMul_add_left (mDag O), mMul_add_left sd, mTrace_add]
      let P1 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mMul (mDag X) X) O))))
      let P2 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O (mMul (mDag X) X)))))
      let Q1 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mDag X) (mMul O X)))))
      change ComplexQ.ofRat (-2) * (Q1 + -(ComplexQ.ofRat (RatQ.mk 1 2 (by omega)) * (P1 + P2))) =
           ((P1 + P2) + -Q1) + -Q1
      rw [ComplexQ.left_distrib, ComplexQ.mul_neg, ← ComplexQ.mul_assoc, ← ComplexQ.ofRat_mul]
      have hm2h : (-2 : RatQ) * RatQ.mk 1 2 (by omega) = -1 := RatQ.eq_mk (by show ((-2) * 1) * 1 = (-1) * (1 * 2); omega)
      rw [hm2h]
      have hneg1 : -(ComplexQ.ofRat (-1) * (P1 + P2)) = P1 + P2 := by
        have h1 : ComplexQ.ofRat (-1) = -(1 : ComplexQ) := by ext; rfl; exact RatQ.neg_zero.symm
        rw [h1, ComplexQ.neg_mul, ComplexQ.one_mul, ComplexQ.neg_neg]
      have hm2 : ComplexQ.ofRat (-2) * Q1 = (-Q1) + (-Q1) := by
        have h1 : (-2 : RatQ) = (-1 : RatQ) + (-1 : RatQ) := RatQ.eq_mk (by show (-2) * (1 * 1) = ((-1) * 1 + (-1) * 1) * 1; omega)
        rw [h1, ComplexQ.ofRat_add, ComplexQ.right_distrib]
        have hn1 : ComplexQ.ofRat (-1) = -(1 : ComplexQ) := by ext; rfl; exact RatQ.neg_zero.symm
        rw [hn1, ComplexQ.neg_mul, ComplexQ.one_mul]
      rw [hneg1, hm2]; ac_rfl
    have hR1 := hRexp A
    have hR2 := hRexp (mDag A)
    rw [mDag_dag] at hR2
    rw [hL1, hL2, ComplexQ.left_distrib, hR1, hR2]
    let U1 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mMul (mDag A) A) O))))
    let U2 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mDag A) (mMul O A)))))
    let U3 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul A (mMul O (mDag A))))))
    let U4 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O (mMul A (mDag A))))))
    let V1 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul (mMul A (mDag A)) O))))
    let V4 := mTrace (mMul sd (mMul (mDag O) (mMul sd (mMul O (mMul (mDag A) A)))))
    change (((U1 + -U2) + -U3) + U4) + (((V1 + -U3) + -U2) + V4) =
           (((U1 + V4) + -U2) + -U2) + (((V1 + U4) + -U3) + -U3)
    ac_rfl
  refine ⟨hstat, ?_⟩
  unfold dirichletSingle kmsNormSq
  have hre := congrArg ComplexQ.re hcomm_sum
  rw [ComplexQ.re_add, ComplexQ.re_ofRat_mul, ComplexQ.re_add] at hre
  have hsm : ∀ (X : CMat d), (kmsInner s O (mSmulQ γ (gklsHeis X O))).re =
      γ * (kmsInner s O (gklsHeis X O)).re := by
    intro X; unfold kmsInner
    rw [mMul_smulQ_right (mDiagQ s) γ, mMul_smulQ_right (mDag O) γ, mMul_smulQ_right (mDiagQ s) γ,
        mTrace_smulQ, ComplexQ.re_ofRat_mul]
  rw [hsm A, hsm (mDag A), hre]
  let x1 := (kmsInner s O (gklsHeis A O)).re
  let x2 := (kmsInner s O (gklsHeis (mDag A) O)).re
  have h2ne : (2 : RatQ) ≠ 0 := (RatQ.pos_of_nat (n := 2) (by omega)).2.symm
  change -(γ * x1) + -(γ * x2) = (γ * RatQ.inv 2) * ((-2) * (x1 + x2))
  have hhalf : RatQ.inv 2 * (-2 : RatQ) = -1 := by
    rw [RatQ.mul_comm, show (-2 : RatQ) = -(2 : RatQ) from rfl, RatQ.neg_mul, RatQ.mul_inv_cancel h2ne]
  rw [← RatQ.neg_add, ← RatQ.left_distrib]
  calc -(γ * (x1 + x2)) = (-1) * (γ * (x1 + x2)) := by rw [show (-1 : RatQ) = -(1 : RatQ) from rfl, RatQ.neg_mul, RatQ.one_mul]
    _ = (RatQ.inv 2 * (-2 : RatQ)) * (γ * (x1 + x2)) := by rw [hhalf]
    _ = (γ * RatQ.inv 2) * ((-2) * (x1 + x2)) := by ac_rfl

/-- **Audit Theorem 33 (`bohr_pair_exact_sech_law`).**
    For any Bohr pair `±ω` (`r = e^{-βω/2} > 0`, `γ(-ω) = r² γ(ω)`, `γ(ω) > 0`), any
    Hermitian observable `O = O†` with `‖[S(ω), O]‖_{2,σ}² > 0`, the exact pair Dirichlet form
    `E_exact = (1/2)(r γ)(‖[S, O]‖² + ‖[S†, O]‖²)` and naive plain-commutator sum
    `E_naive = (1/2) γ ‖[S, O]‖² + (1/2)(r² γ) ‖[S†, O]‖²` obey the exact universal law:
    `E_exact / E_naive = 2r / (1 + r²) = sech(βω/2)`. -/
theorem bohr_pair_exact_sech_law {d : Nat} (s : Fin d → RatQ) (S O : CMat d)
    (γ r : RatQ) (hO : mDag O = O) (hγ : 0 < γ) (hr : 0 < r)
    (hcomm_pos : 0 < kmsNormSq s (mComm S O)) :
    let half := RatQ.mk 1 2 (by omega)
    let E_exact := half * (r * γ) * (kmsNormSq s (mComm S O) + kmsNormSq s (mComm (mDag S) O))
    let E_naive := half * γ * kmsNormSq s (mComm S O) + half * (r * r * γ) * kmsNormSq s (mComm (mDag S) O)
    E_exact / E_naive = (2 * r) / (1 + r * r) := by
  intro half E_exact E_naive
  have _ := hr
  have hsym := kmsNormSq_comm_dag_of_herm s S O hO
  let c := kmsNormSq s (mComm S O)
  have h11 : (2 : RatQ) = 1 + 1 := RatQ.eq_mk (by show 2 * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
  have hE1 : E_exact = (2 * r) * (half * γ * c) := by
    change half * (r * γ) * (c + kmsNormSq s (mComm (mDag S) O)) = (2 * r) * (half * γ * c)
    rw [hsym]
    have hc2 : c + c = 2 * c := by rw [h11, RatQ.right_distrib, RatQ.one_mul]
    rw [hc2]; ac_rfl
  have hE2 : E_naive = (1 + r * r) * (half * γ * c) := by
    change half * γ * c + half * (r * r * γ) * kmsNormSq s (mComm (mDag S) O) = (1 + r * r) * (half * γ * c)
    rw [hsym]
    have hterm : half * (r * r * γ) * c = (r * r) * (half * γ * c) := by ac_rfl
    rw [hterm, RatQ.right_distrib, RatQ.one_mul]
  have hhalf_pos : 0 < half := ⟨by show (0 : Int) * 2 ≤ 1 * 1; omega, fun h => by
    have := Quotient.exact h; unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at this; simp at this⟩
  have hbase_pos : 0 < half * γ * c := RatQ.mul_pos (RatQ.mul_pos hhalf_pos hγ) hcomm_pos
  have hden_pos : 0 < 1 + r * r := RatQ.add_pos_of_pos_of_nonneg (RatQ.pos_of_nat (n := 1) (by omega)) (RatQ.sq_nonneg r)
  have hbase0 : half * γ * c ≠ 0 := hbase_pos.2.symm
  have hden0 : 1 + r * r ≠ 0 := hden_pos.2.symm
  rw [hE1, hE2]
  have hinv_prod : RatQ.inv ((1 + r * r) * (half * γ * c)) =
                   RatQ.inv (1 + r * r) * RatQ.inv (half * γ * c) := by
    have hm : ((1 + r * r) * (half * γ * c)) * (RatQ.inv (1 + r * r) * RatQ.inv (half * γ * c)) = 1 := by
      calc ((1 + r * r) * (half * γ * c)) * (RatQ.inv (1 + r * r) * RatQ.inv (half * γ * c))
          = ((1 + r * r) * RatQ.inv (1 + r * r)) * ((half * γ * c) * RatQ.inv (half * γ * c)) := by ac_rfl
        _ = 1 * 1 := by rw [RatQ.mul_inv_cancel hden0, RatQ.mul_inv_cancel hbase0]
        _ = 1 := RatQ.one_mul 1
    have h2 := congrArg (fun t => RatQ.inv ((1 + r * r) * (half * γ * c)) * t) hm
    have hp0 : (1 + r * r) * (half * γ * c) ≠ 0 := (RatQ.mul_pos hden_pos hbase_pos).2.symm
    rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel hp0, RatQ.one_mul, RatQ.mul_one] at h2
    exact h2.symm
  show ((2 * r) * (half * γ * c)) * RatQ.inv ((1 + r * r) * (half * γ * c)) = (2 * r) * RatQ.inv (1 + r * r)
  rw [hinv_prod]
  calc ((2 * r) * (half * γ * c)) * (RatQ.inv (1 + r * r) * RatQ.inv (half * γ * c))
      = ((2 * r) * RatQ.inv (1 + r * r)) * ((half * γ * c) * RatQ.inv (half * γ * c)) := by ac_rfl
    _ = ((2 * r) * RatQ.inv (1 + r * r)) * 1 := by rw [RatQ.mul_inv_cancel hbase0]
    _ = (2 * r) * RatQ.inv (1 + r * r) := RatQ.mul_one _

/-- **Audit Theorem 34 (`bohr_pair_sech_rational_witnesses`).**
    Exact rational benchmarks of `sech(βω/2) = 2r / (1 + r²)` explaining Version 1's 20%–57%
    numerical discrepancies: `r = 1/2 ↦ 4/5` (20% error), `r = 1/3 ↦ 3/5` (40% error),
    `r = 1/4 ↦ 8/17` (52.94% error), and `r = 1/5 ↦ 5/13` (61.54% error). -/
theorem bohr_pair_sech_rational_witnesses :
    let f := fun r : RatQ => (2 * r) / (1 + r * r)
    f (RatQ.mk 1 2 (by omega)) = RatQ.mk 4 5 (by omega) ∧
    f (RatQ.mk 1 3 (by omega)) = RatQ.mk 3 5 (by omega) ∧
    f (RatQ.mk 1 4 (by omega)) = RatQ.mk 8 17 (by omega) ∧
    f (RatQ.mk 1 5 (by omega)) = RatQ.mk 5 13 (by omega) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply RatQ.eq_mk; decide
  · apply RatQ.eq_mk; decide
  · apply RatQ.eq_mk; decide
  · apply RatQ.eq_mk; decide

/-! ## Part 7: Spectral Characterization, Witness Floor C1, and Nonlinear Two-Level Bounds (Section 6) -/

/-- **Audit Theorem 35 (`omega0_kernel_iff_commutant`).**
    For faithful `σ` (`s_i > 0`) and nonnegative multi-channel weights `μ_r ≥ 0`:
    `E_σ^{(0)}(O) = 0 ↔ ∀ r, 0 < μ r → [K_r, O] = 0`. -/
theorem omega0_kernel_iff_commutant {d m : Nat} (s : Fin d → RatQ)
    (μ : Fin m → RatQ) (K : Fin m → CMat d) (O : CMat d)
    (hs : ∀ i, 0 < s i) (hμ : ∀ r, 0 ≤ μ r)
    (hKh : ∀ r, mDag (K r) = K r)
    (hKc : ∀ r, mMul (K r) (mDiagQ s) = mMul (mDiagQ s) (K r)) :
    finSumQ m (fun r => dirichletSingle s (μ r) (K r) O) = 0 ↔
    ∀ r, 0 < μ r → mComm (K r) O = mZero := by
  have hident := (omega0_multichannel_dirichlet_identity s μ K O hKh hKc).1
  rw [hident]
  have hhalf_pos : (0 : RatQ) < RatQ.mk 1 2 (by omega) := ⟨by show (0 : Int) * 2 ≤ 1 * 1; omega, fun h => by
    have := Quotient.exact h; unfold HasEquiv.Equiv instHasEquivOfSetoid rawSetoid rawEquiv at this; simp at this⟩
  constructor
  · intro hz r hμr
    have hsum0 : finSumQ m (fun r => μ r * kmsNormSq s (mComm (K r) O)) = 0 := by
      have hm := congrArg (fun t => RatQ.inv (RatQ.mk 1 2 (by omega)) * t) hz
      rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel hhalf_pos.2.symm, RatQ.one_mul, RatQ.mul_zero] at hm
      exact hm
    have hterm0 := finSumQ_eq_zero_of_nonneg
      (fun k => RatQ.mul_nonneg (hμ k) (kmsNormSq_nonneg (fun i => (hs i).1) _)) hsum0 r
    have hn0 : kmsNormSq s (mComm (K r) O) = 0 := by
      have hm := congrArg (fun t => RatQ.inv (μ r) * t) hterm0
      rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel hμr.2.symm, RatQ.one_mul, RatQ.mul_zero] at hm
      exact hm
    exact (kmsNormSq_eq_zero_iff hs _).mp hn0
  · intro hcomm
    have hzero : finSumQ m (fun r => μ r * kmsNormSq s (mComm (K r) O)) = 0 := by
      rw [finSumQ_congr (g := fun _ => 0)]
      · exact finSumQ_zero m
      · intro r
        open Classical in
        by_cases hμ0 : μ r = 0
        · rw [hμ0, RatQ.zero_mul]
        · have hpos : 0 < μ r := ⟨hμ r, fun h => hμ0 h.symm⟩
          rw [hcomm r hpos, (kmsNormSq_eq_zero_iff hs mZero).mpr rfl, RatQ.mul_zero]
    rw [hzero, RatQ.mul_zero]

/-- **Audit Theorem 36 (`omega0_diagonal_spectral_formula`).**
    For diagonal Hermitian couplings `K_r = diag(v_r)`, the multi-channel `ω = 0` Dirichlet form
    diagonalizes exactly in the matrix-unit basis:
    `E_σ^{(0)}(O) = ∑_{i,j} Γ_{ij}^{(0)} s_i s_j |O_{ij}|²`,
    where `Γ_{ij}^{(0)} = (1/2) ∑_r μ_r (v_r(i) - v_r(j))²`. -/
theorem omega0_diagonal_spectral_formula {d m : Nat} (s : Fin d → RatQ)
    (μ : Fin m → RatQ) (v : Fin m → Fin d → RatQ) (O : CMat d) :
    let K : Fin m → CMat d := fun r => mDiagQ (v r)
    let half := RatQ.mk 1 2 (by omega)
    let Γ0 : Fin d → Fin d → RatQ :=
      fun i j => half * finSumQ m (fun r => μ r * ((v r i - v r j) * (v r i - v r j)))
    finSumQ m (fun r => dirichletSingle s (μ r) (K r) O) =
      finSumQ d (fun i => finSumQ d (fun j => Γ0 i j * ((s i * s j) * ComplexQ.normSq (O i j)))) := by
  intro K half Γ0
  have hKh : ∀ r, mDag (K r) = K r := by
    intro r; funext i j; unfold K mDag mDiagQ
    by_cases h : i = j
    · subst h; simp [ComplexQ.conj_ofRat]
    · have h' : j ≠ i := fun he => h he.symm; simp [h, h', ComplexQ.conj_zero]
  have hKc : ∀ r, mMul (K r) (mDiagQ s) = mMul (mDiagQ s) (K r) := by
    intro r; unfold K; rw [mDiagQ_mul_diagQ, mDiagQ_mul_diagQ]
    funext i j; unfold mDiagQ; by_cases h : i = j <;> simp [h, RatQ.mul_comm]
  rw [(omega0_multichannel_dirichlet_identity s μ K O hKh hKc).1]
  have hcomm_entry : ∀ r, kmsNormSq s (mComm (K r) O) =
      finSumQ d (fun i => finSumQ d (fun j =>
        ((v r i - v r j) * (v r i - v r j)) * ((s i * s j) * ComplexQ.normSq (O i j)))) := by
    intro r; rw [kmsNormSq_eq_doubleSum]
    apply finSumQ_congr; intro i; apply finSumQ_congr; intro j
    unfold mComm K mSub; rw [mMul_diagQ_left, mMul_diagQ_right]
    have hdiff : ComplexQ.ofRat (v r i) * O i j - O i j * ComplexQ.ofRat (v r j) =
                 ComplexQ.ofRat (v r i - v r j) * O i j := by
      rw [ComplexQ.mul_comm (O i j) (ComplexQ.ofRat (v r j)), ComplexQ.ofRat_sub,
          ComplexQ.sub_eq_add_neg, ComplexQ.sub_eq_add_neg, ComplexQ.right_distrib, ComplexQ.neg_mul]
    rw [hdiff, ComplexQ.normSq_ofRat_mul]; ac_rfl
  have h1 : finSumQ m (fun r => μ r * kmsNormSq s (mComm (K r) O)) =
            finSumQ d (fun i => finSumQ d (fun j =>
              (finSumQ m (fun r => μ r * ((v r i - v r j) * (v r i - v r j)))) *
              ((s i * s j) * ComplexQ.normSq (O i j)))) := by
    calc finSumQ m (fun r => μ r * kmsNormSq s (mComm (K r) O))
        = finSumQ m (fun r => finSumQ d (fun i => finSumQ d (fun j =>
            (μ r * ((v r i - v r j) * (v r i - v r j))) * ((s i * s j) * ComplexQ.normSq (O i j))))) := by
            apply finSumQ_congr; intro r; rw [hcomm_entry r, ← finSumQ_mul_left]
            apply finSumQ_congr; intro i; rw [← finSumQ_mul_left]
            apply finSumQ_congr; intro j; ac_rfl
      _ = finSumQ d (fun i => finSumQ m (fun r => finSumQ d (fun j =>
            (μ r * ((v r i - v r j) * (v r i - v r j))) * ((s i * s j) * ComplexQ.normSq (O i j))))) := finSumQ_comm _
      _ = finSumQ d (fun i => finSumQ d (fun j => finSumQ m (fun r =>
            (μ r * ((v r i - v r j) * (v r i - v r j))) * ((s i * s j) * ComplexQ.normSq (O i j))))) := by
            apply finSumQ_congr; intro i; exact finSumQ_comm _
      _ = finSumQ d (fun i => finSumQ d (fun j =>
            (finSumQ m (fun r => μ r * ((v r i - v r j) * (v r i - v r j)))) *
            ((s i * s j) * ComplexQ.normSq (O i j)))) := by
            apply finSumQ_congr; intro i; apply finSumQ_congr; intro j; rw [finSumQ_mul_right]
  rw [h1, ← finSumQ_mul_left]
  apply finSumQ_congr; intro i; rw [← finSumQ_mul_left]
  apply finSumQ_congr; intro j; dsimp only [Γ0, half]; ac_rfl

/-- **Audit Theorem 37 (`omega0_uniform_floor_and_witness_C1`).**
    (1) *(Level-Separation Uniform Floor)* If `∀ i ≠ j, Δ_min ≤ Γ_{ij}^{(0)}`, then for every
    purely energy-coherent observable `O` (`∀ i, O i i = 0`), `Δ_min * ‖O‖_{2,σ}² ≤ E_σ^{(0)}(O)`.
    (2) *(Witness Floor C1, v1 Corollary 5.7)* If `c ‖O‖_{2,σ}² ≤ ‖[S(0), O]‖_{2,σ}²` and `γ ≥ 0`,
    then `(γ/2) c ‖O‖_{2,σ}² ≤ E_σ^{(0)}(O)`. -/
theorem omega0_uniform_floor_and_witness_C1 {d m : Nat} (s : Fin d → RatQ)
    (hs : ∀ i, 0 ≤ s i)
    (μ : Fin m → RatQ) (v : Fin m → Fin d → RatQ) (O : CMat d) (Δmin : RatQ)
    (hdiag0 : ∀ i, O i i = 0)
    (hsep : ∀ i j, i ≠ j →
      Δmin ≤ (RatQ.mk 1 2 (by omega)) * finSumQ m (fun r => μ r * ((v r i - v r j) * (v r i - v r j))))
    (γ c : RatQ) (S : CMat d) (hγ : 0 ≤ γ) (hSh : mDag S = S)
    (hSc : mMul S (mDiagQ s) = mMul (mDiagQ s) S)
    (hwit : c * kmsNormSq s O ≤ kmsNormSq s (mComm S O)) :
    Δmin * kmsNormSq s O ≤ finSumQ m (fun r => dirichletSingle s (μ r) (mDiagQ (v r)) O) ∧
    (γ / 2) * (c * kmsNormSq s O) ≤ dirichletSingle s γ S O := by
  constructor
  · rw [omega0_diagonal_spectral_formula s μ v O, kmsNormSq_eq_doubleSum, ← finSumQ_mul_left]
    refine finSumQ_le_finSumQ (fun i => ?_)
    rw [← finSumQ_mul_left]
    refine finSumQ_le_finSumQ (fun j => ?_)
    by_cases hij : i = j
    · subst hij
      have h0 : ComplexQ.normSq (O i i) = 0 := (ComplexQ.normSq_eq_zero_iff _).mpr (hdiag0 i)
      rw [h0, RatQ.mul_zero, RatQ.mul_zero, RatQ.mul_zero]; exact RatQ.le_refl 0
    · have hnn : 0 ≤ (s i * s j) * ComplexQ.normSq (O i j) :=
        RatQ.mul_nonneg (RatQ.mul_nonneg (hs i) (hs j)) (ComplexQ.normSq_nonneg (O i j))
      exact RatQ.mul_le_mul_of_nonneg_right (hsep i j hij) hnn
  · rw [omega0_single_channel_dirichlet_identity s γ S O hSh hSc]
    have hγ2 : 0 ≤ γ / 2 := RatQ.mul_nonneg hγ (RatQ.pos_inv (RatQ.pos_of_nat (n := 2) (by omega))).1
    exact RatQ.mul_le_mul_of_nonneg_left hwit hγ2

/-- **Audit Theorem 38 (`nonlinear_two_level_block_and_taylor_convexity`).**
    (1) *(Strict Convexity of Every Monomial `u^{n+1}` in the Taylor expansion of `g(u)`)*:
    For all `0 ≤ u_0 < u_1` and every `n ≥ 1`, `u_1^{n+1} - u_0^{n+1} < (n + 1) u_1^n (u_1 - u_0)`.
    (2) *(Full-Rank Block-Direct-Sum Nonlinear Lower Floor)*:
    If `q_b ≥ 0`, `C_b ≥ 0`, `r_min * C_b ≤ L_b` for each block `b`, and `L_neq ≥ 0`, then
    `r_min * (∑_b q_b C_b) ≤ L_neq + ∑_b q_b L_b`. -/
theorem nonlinear_two_level_block_and_taylor_convexity
    {u0 u1 : RatQ} (hu0 : 0 ≤ u0) (h01 : u0 < u1) (n : Nat) (hn : 1 ≤ n)
    {K : Nat} (q C L : Fin K → RatQ) (rmin Lneq : RatQ)
    (hq : ∀ b, 0 ≤ q b) (hLneq : 0 ≤ Lneq)
    (hblock : ∀ b, rmin * C b ≤ L b) :
    RatQ.pow u1 (n + 1) - RatQ.pow u0 (n + 1) <
      RatQ.ofInt (Int.ofNat (n + 1)) * RatQ.pow u1 n * (u1 - u0) ∧
    rmin * finSumQ K (fun b => q b * C b) ≤ Lneq + finSumQ K (fun b => q b * L b) := by
  have hu1 : 0 < u1 := ⟨RatQ.le_trans hu0 h01.1, fun hz => h01.2 (RatQ.le_antisymm h01.1 (hz ▸ hu0))⟩
  have hdiff_pos : 0 < u1 - u0 := (RatQ.lt_iff_pos_sub u0 u1).mp h01
  have htelesc : ∀ (m : Nat),
      RatQ.pow u1 (m + 1) - RatQ.pow u0 (m + 1) =
      (u1 - u0) * finSumQ (m + 1) (fun j => RatQ.pow u1 j.val * RatQ.pow u0 (m - j.val)) := by
    intro m
    induction m with
    | zero =>
      simp only [RatQ.pow, RatQ.one_mul, finSumQ, Nat.sub_self, RatQ.zero_add, RatQ.mul_one]
    | succ k ih =>
      -- Factor `u1^{k+2} - u0^{k+2} = (u1^{k+1} - u0^{k+1}) u0 + u1^{k+1} (u1 - u0)`
      have hsplit : RatQ.pow u1 (k + 2) - RatQ.pow u0 (k + 2) =
                    (RatQ.pow u1 (k + 1) - RatQ.pow u0 (k + 1)) * u0 + RatQ.pow u1 (k + 1) * (u1 - u0) := by
        simp only [RatQ.pow]
        let a := RatQ.pow u1 (k + 1); let b := RatQ.pow u0 (k + 1)
        change a * u1 + -(b * u0) = (a + -b) * u0 + a * (u1 + -u0)
        rw [RatQ.right_distrib, RatQ.left_distrib, RatQ.neg_mul, RatQ.mul_neg,
            RatQ.add_comm (a * u0) (-(b * u0)), RatQ.add_assoc (-(b * u0)) (a * u0),
            RatQ.add_comm (a * u1) (-(a * u0)), ← RatQ.add_assoc (a * u0) (-(a * u0)),
            RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_comm]
      rw [hsplit, ih]
      change (u1 - u0) * finSumQ (k + 1) (fun j => RatQ.pow u1 j.val * RatQ.pow u0 (k - j.val)) * u0 +
             RatQ.pow u1 (k + 1) * (u1 - u0) =
             (u1 - u0) * (finSumQ (k + 1) (fun j : Fin (k + 1) =>
               RatQ.pow u1 j.castSucc.val * RatQ.pow u0 (k + 1 - j.castSucc.val)) +
               RatQ.pow u1 (k + 1) * RatQ.pow u0 (k + 1 - (k + 1)))
      have hsum_u0 : finSumQ (k + 1) (fun j : Fin (k + 1) =>
          RatQ.pow u1 j.castSucc.val * RatQ.pow u0 (k + 1 - j.castSucc.val)) =
          finSumQ (k + 1) (fun j : Fin (k + 1) => RatQ.pow u1 j.val * RatQ.pow u0 (k - j.val)) * u0 := by
        rw [← finSumQ_mul_right]
        apply finSumQ_congr; intro j
        have hsub : k + 1 - j.val = (k - j.val) + 1 := by omega
        show RatQ.pow u1 j.val * RatQ.pow u0 (k + 1 - j.val) =
             RatQ.pow u1 j.val * RatQ.pow u0 (k - j.val) * u0
        rw [hsub, RatQ.pow, RatQ.mul_assoc]
      rw [hsum_u0, Nat.sub_self, RatQ.pow, RatQ.mul_one, RatQ.left_distrib]
      ac_rfl
  constructor
  · rw [htelesc n]
    have hsum_lt : finSumQ (n + 1) (fun j => RatQ.pow u1 j.val * RatQ.pow u0 (n - j.val)) <
                   RatQ.ofInt (Int.ofNat (n + 1)) * RatQ.pow u1 n := by
      -- Every term `j` satisfies `u1^j u0^{n-j} ≤ u1^n`, and `j = 0` gives strict `u0^n < u1^n` since `n ≥ 1`!
      have hterm_le : ∀ (j : Fin (n + 1)),
          RatQ.pow u1 j.val * RatQ.pow u0 (n - j.val) ≤ RatQ.pow u1 n := by
        intro j
        have hpow_add : ∀ (a b : Nat), RatQ.pow u1 a * RatQ.pow u1 b = RatQ.pow u1 (a + b) := by
          intro a b; induction b with
          | zero => simp [RatQ.pow, RatQ.mul_one]
          | succ b ihb => simp only [RatQ.pow, ← RatQ.mul_assoc, ihb]; rfl
        have hle_u0 : RatQ.pow u0 (n - j.val) ≤ RatQ.pow u1 (n - j.val) := by
          cases hnj : n - j.val with
          | zero => exact RatQ.le_refl 1
          | succ k => exact (RatQ.pow_lt_pow_of_lt hu0 h01 (k + 1) (Nat.succ_pos k)).1
        have h1 := RatQ.mul_le_mul_of_nonneg_left hle_u0 (RatQ.pow_nonneg hu1.1 j.val)
        rw [hpow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)] at h1
        exact h1
      have hconst_sum : ∀ (k : Nat) (x : RatQ),
          finSumQ k (fun _ => x) = RatQ.ofInt (Int.ofNat k) * x := by
        intro k x; induction k with
        | zero => simp [finSumQ]; show (0 : RatQ) = 0 * x; rw [RatQ.zero_mul]
        | succ k ihk =>
          simp only [finSumQ, ihk]
          have hsucc : RatQ.ofInt (Int.ofNat (k + 1)) = RatQ.ofInt (Int.ofNat k) + 1 :=
            RatQ.eq_mk (by show (Int.ofNat (k + 1)) * (1 * 1) = (Int.ofNat k * 1 + 1 * 1) * 1; grind)
          rw [hsucc, RatQ.right_distrib, RatQ.one_mul]
      rw [← hconst_sum (n + 1) (RatQ.pow u1 n)]
      have hle_all := finSumQ_le_finSumQ hterm_le
      refine ⟨hle_all, fun heq => ?_⟩
      -- If sums are equal, then every nonnegative difference `u1^n - u1^j u0^{n-j} = 0`, contradicting `j = 0`.
      have hdiff_zero : finSumQ (n + 1) (fun j => RatQ.pow u1 n - RatQ.pow u1 j.val * RatQ.pow u0 (n - j.val)) = 0 := by
        have hadd_eq : finSumQ (n + 1) (fun j => RatQ.pow u1 j.val * RatQ.pow u0 (n - j.val)) +
                       finSumQ (n + 1) (fun j => RatQ.pow u1 n - RatQ.pow u1 j.val * RatQ.pow u0 (n - j.val)) =
                       finSumQ (n + 1) (fun _ => RatQ.pow u1 n) := by
          rw [← finSumQ_add]
          apply finSumQ_congr; intro j
          show RatQ.pow u1 j.val * RatQ.pow u0 (n - j.val) +
               (RatQ.pow u1 n + -(RatQ.pow u1 j.val * RatQ.pow u0 (n - j.val))) = RatQ.pow u1 n
          rw [RatQ.add_comm (RatQ.pow u1 n), ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
        rw [heq] at hadd_eq
        have hsub := congrArg (fun t => t + -(finSumQ (n + 1) (fun _ => RatQ.pow u1 n))) hadd_eq
        rw [RatQ.add_comm (finSumQ (n + 1) (fun _ => RatQ.pow u1 n)), RatQ.add_assoc,
            RatQ.add_neg_cancel, RatQ.add_zero] at hsub
        exact hsub
      have hj0 := finSumQ_eq_zero_of_nonneg (fun j => RatQ.sub_nonneg_of_le (hterm_le j)) hdiff_zero ⟨0, Nat.succ_pos n⟩
      simp only [RatQ.pow, RatQ.one_mul, Nat.sub_zero] at hj0
      have hstrict : RatQ.pow u0 n < RatQ.pow u1 n := RatQ.pow_lt_pow_of_lt hu0 h01 n hn
      have hpos_d : 0 < RatQ.pow u1 n - RatQ.pow u0 n := (RatQ.lt_iff_pos_sub _ _).mp hstrict
      exact hpos_d.2 hj0.symm
    have hmul : (u1 - u0) * finSumQ (n + 1) (fun j => RatQ.pow u1 j.val * RatQ.pow u0 (n - j.val)) <
                (u1 - u0) * (RatQ.ofInt (Int.ofNat (n + 1)) * RatQ.pow u1 n) := by
      refine ⟨RatQ.mul_le_mul_of_nonneg_left hsum_lt.1 hdiff_pos.1, fun heq => hsum_lt.2 ?_⟩
      have hm := congrArg (fun t => RatQ.inv (u1 - u0) * t) heq
      rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel hdiff_pos.2.symm, RatQ.one_mul,
          ← RatQ.mul_assoc, RatQ.inv_mul_cancel hdiff_pos.2.symm, RatQ.one_mul] at hm
      exact hm
    rw [RatQ.mul_comm (u1 - u0) (RatQ.ofInt (Int.ofNat (n + 1)) * RatQ.pow u1 n)] at hmul
    exact hmul
  · have hsum_le : rmin * finSumQ K (fun b => q b * C b) ≤ finSumQ K (fun b => q b * L b) := by
      rw [← finSumQ_mul_left]
      refine finSumQ_le_finSumQ (fun b => ?_)
      have h1 : rmin * (q b * C b) = q b * (rmin * C b) := by
        rw [← RatQ.mul_assoc, RatQ.mul_comm rmin (q b), RatQ.mul_assoc]
      rw [h1]
      exact RatQ.mul_le_mul_of_nonneg_left (hblock b) (hq b)
    have hadd := RatQ.add_le_add hLneq hsum_le
    rw [RatQ.zero_add] at hadd
    exact hadd

end RIPUOmegaZero
