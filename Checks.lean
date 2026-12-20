import Balance_Game
import Lean

/-! Reproducible public interface and transitive axiom check. -/
#check Balance_Game.Even.theoremE
#check Balance_Game.Even.concreteWin
#check Balance_Game.Even.not_universal
#print Balance_Game.Even.Computes
#check Balance_Game.Even.decode_offers
#check Balance_Game.Even.decode_offer
#check Balance_Game.Even.reachable_replay
#check Balance_Game.Even.replay_of_reachable
#check Balance_Game.Even.Computes.reply
#check Balance_Game.Even.tapeSix
#check Balance_Game.Even.computableStrategy_unordered
#check Balance_Game.Even.computableStrategy_wins
#check Balance_Game.Even.tapeStrategy
#check Balance_Game.Even.uniform_computable_win
#check Balance_Game.Even.computable_concrete_win
#check Balance_Game.Even.uniform_tape_replies
#check Balance_Game.Balance.clipped
#check Balance_Game.Balance.theoremD
#check Balance_Game.Balance.Wins.mono
#check Balance_Game.Balance.defense_wins
#print Balance_Game.Balance.Computes
#check Balance_Game.Balance.uniform_computable_win
#check Balance_Game.Balance.each_move
#check Balance_Game.Balance.total_extension
#check Balance_Game.Main.realized
#print Balance_Game.Machine.Claims
#check Balance_Game.Main.includes_tm
#check Balance_Game.Main.optimal
#check Balance_Game.Main.ordinaryABC
#print Balance_Game.Main.TapeCompilation
#check Balance_Game.Degrees.paperABC
#print Balance_Game.Machine.Turing.Enumerable
#print Balance_Game.Main.ExactTapeCosts
#print Balance_Game.Degrees.Shortest
#print Balance_Game.Main.TapeOptimal
#check Balance_Game.Main.compiled
#check Balance_Game.Main.exact_sets
#check Balance_Game.Bare.tapeDefense
#check Balance_Game.Bare.decode_history
#check Balance_Game.Bare.decode_reply
#check Balance_Game.Bare.realize
#check Balance_Game.Stack.toTape
#check Balance_Game.Bare.toStack
#check Balance_Game.Bare.interpreter
#check Balance_Game.Main.standard
#check Balance_Game.Main.allResults
#check Balance_Game.Main.verified
#check Balance_Game.Main.theoremA
#check Balance_Game.Main.theoremB
#print Balance_Game.Main.ColumnClaims
#check Balance_Game.Main.theoremB_columns
#check Balance_Game.Main.columnsAnyOptimal
#check Balance_Game.Main.theoremC
#check Balance_Game.Main.anyOptimal

open Lean in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for name in [``Balance_Game.Even.theoremE, ``Balance_Game.Even.concreteWin, ``Balance_Game.Even.not_universal,
      ``Balance_Game.Even.unordered,
      ``Balance_Game.Even.decode_offers, ``Balance_Game.Even.decode_offer,
      ``Balance_Game.Even.reachable_replay, ``Balance_Game.Even.replay_of_reachable,
      ``Balance_Game.Even.Computes.reply, ``Balance_Game.Even.tapeSix,
      ``Balance_Game.Even.computableStrategy_unordered, ``Balance_Game.Even.computableStrategy_wins,
      ``Balance_Game.Even.tapeStrategy, ``Balance_Game.Even.uniform_computable_win,
      ``Balance_Game.Even.computable_concrete_win, ``Balance_Game.Even.uniform_tape_replies,
      ``Balance_Game.Balance.clipped, ``Balance_Game.Balance.theoremD, ``Balance_Game.Balance.each_move,
      ``Balance_Game.Balance.Wins.mono, ``Balance_Game.Balance.defense_wins,
      ``Balance_Game.Balance.uniform_computable_win,
      ``Balance_Game.Balance.total_extension, ``Balance_Game.Main.realized, ``Balance_Game.Main.ordinaryABC,
      ``Balance_Game.Main.includes_tm, ``Balance_Game.Main.optimal, ``Balance_Game.Degrees.paperABC,
      ``Balance_Game.Main.compiled, ``Balance_Game.Main.exact_sets, ``Balance_Game.Bare.tapeDefense,
      ``Balance_Game.Bare.decode_history, ``Balance_Game.Bare.decode_reply, ``Balance_Game.Bare.realize,
      ``Balance_Game.Stack.toTape, ``Balance_Game.Bare.toStack, ``Balance_Game.Bare.interpreter,
      ``Balance_Game.Main.standard, ``Balance_Game.Main.allResults, ``Balance_Game.Main.verified,
      ``Balance_Game.Main.theoremA, ``Balance_Game.Main.theoremB, ``Balance_Game.Main.theoremC,
      ``Balance_Game.Main.anyOptimal, ``Balance_Game.Main.theoremB_columns, ``Balance_Game.Main.columnsAnyOptimal] do
    let deps ← collectAxioms name
    for a in deps do
      unless allowed.contains a do throwError "Unexpected dependency of {name}: {a}"
    logInfo m!"{name} uses only {deps}"

/-! Cheap executable tests, not substitutes for the proofs. -/
#guard Balance_Game.Even.decodeOffers (Balance_Game.Even.encodeOffers [[], [3,0], [4,7]]) ==
  [[], [3,0], [4,7]]
-- Small five-room inputs exercising distinct and equal endpoints, respectively.
#guard (Balance_Game.Online.step Balance_Game.Online.init [1,2,3,4,5]).1 == [2]
#guard (Balance_Game.Online.step Balance_Game.Online.init [0,3,87,100,231]).1 == [0]
#guard Balance_Game.Balance.defense [] 1 == none
#guard Balance_Game.Balance.defense [(1,none)] 5 == none
#guard Balance_Game.Balance.defense [(1,none)] 1 == none
#guard Balance_Game.Balance.defense [(1,some 99)] 3 == none

/-! Execute real finite row tables with a short clock. The nontermination
case below only tests this clock; the simulation theorem addresses all clocks. -/
open Balance_Game.Stack Balance_Game.Machine
#guard Turing.run (Tape.compile .skip) [true,false] [false] 100 == some [true,false]
#guard Turing.run (Tape.compile .fail) [true] [] 100 == none
#guard Turing.run (Tape.compile (.pop .b .fail .fail (.push .a false))) [true] [true]
  100 == some [false,true]
