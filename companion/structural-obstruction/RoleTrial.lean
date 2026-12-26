/- Original three-trial rules used by ReportTest. A refusal ends the trace. -/
namespace KernelRoleTrial

def trace {X C Y : Type} (step : C → X → Option (Y × X)) : List C → X → List (Option Y)
  | [], _ => []
  | c :: cs, x => match step c x with
    | none => [none]
    | some (y, x') => some y :: trace step cs x'

inductive Cmd where
  | bind (b : Bool) | assess (i : Fin 3) | acquire (i : Fin 3)
  | relay | report | certify (i : Fin 3) | joint | openGate | latch

inductive Ans where
  | ack | verdict (b : Bool) | reading (n : Nat) | bit (b : Bool)
  deriving DecidableEq

structure State where
  bearer : Bool
  h : Fin 3 → Bool
  origin : Fin 3
  hops : Nat
  a : Bool × Bool
  b : Bool × Bool
  phase : Bool
  latchBit : Bool

def together (a b : Bool × Bool) : Bool := (a.1 && b.1) || (a.2 && b.2)

def value (b : Bool) : Nat := if b then 12 else 8

def step : Cmd → State → Option (Ans × State)
  | .bind b, x => if b = x.bearer then some (.ack,x) else none
  | .assess i, x => some (.verdict (x.h i),x)
  | .acquire i, x => some (.ack,{x with origin := i, hops := 0})
  | .relay, x => some (.ack,{x with hops := x.hops + 1})
  | .report, x => some (.reading (value (x.h x.origin)),x)
  | .certify i, x => if i = x.origin then some (.verdict (x.h x.origin),x) else none
  | .joint, x => if together x.a x.b then some (.ack,x) else none
  | .openGate, x => some (.ack,{x with phase := true})
  | .latch, x => if x.phase then some (.bit x.latchBit,x) else none

end KernelRoleTrial
