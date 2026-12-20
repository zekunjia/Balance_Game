# Verification record — bare tape edition

Checked with Lean 4.24.0, arm64-apple-darwin23.6.0, commit
`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
Toolchain archive SHA-256:
`45145252e273df9dafe596ffd7093e9d1b05f7e6ee3c9b80d4a418742813c59a`.

The Lean sources, manifest, version pin, drivers and script were unpacked
without any compiled artifacts into a fresh directory. `sh verify.sh`
exited 0. See [the captured output](verification-output.txt) and
[build instructions](README.md).

* All 114 Lake jobs completed. All 46 public transitive axiom checks passed.
  The allow-list is `propext`, `Classical.choice`, `Quot.sound`. These are
  exactly the dependencies of `Balance_Game.Main.verified`, `Balance_Game.Main.compiled`,
  `Balance_Game.Main.theoremA`, `Balance_Game.Main.theoremB`, `Balance_Game.Main.theoremB_columns`
  and `Balance_Game.Main.theoremC`.
* All ten executable checks passed: one even-game history round trip,
  two five-room transitions, four balance histories, and three
  finite tape-table tests (identity, a failing command at clock 100, and
  branching on the auxiliary stack followed by a push).
* Kernel replay checked 112 modules, 6843 safe declarations including 4469
  theorem declarations (including generated helpers). It excluded 75
  unsafe/partial compiler and metaprogramming declarations.
* The replay driver rejects new axioms and direct uses of `sorryAx`.
  A separate scan of the proof library found no proof holes, additional
  axioms or native decision shortcuts. The partial metaprogram
  `Balance_Game.Bare.Track.derive` constructs ordinary proof terms; it is not a
  mathematical premise. The replay driver itself is outside the library.

## Scope

The formerly conditional bridge in `Balance_Game/Bridge.lean` now has a closed
proof of both translations in [Balance_Game/Final.lean](Balance_Game/Final.lean). Checked
statements cover ordinary one-tape c.e. domains, exact shortest lengths
and optimality in three modes, A–C including the column assertions, and
invariance under changes of optimal machines. [Balance_Game/Executable.lean](Balance_Game/Executable.lean)
also proves existence of one tape program implementing the total balance
response. [Uniform Theorem D](Balance_Game/Uniform.lean#L33) fixes both the
strategy and the program before quantifying over all game parameters
at least `Balance_Game.Balance.J`. Neither depends on the parameter.

[Uniform Theorem E](Balance_Game/EvenUniform.lean#L28) likewise fixes one
strategy and one tape program for all parameters at or above the six-stage
bound. The program takes the earlier offers and the current offer as inputs.
[Exact computation](Balance_Game/EvenTransfer.lean#L101) covers every
finite input history, and [legal replies](Balance_Game/EvenUniform.lean#L39)
are guaranteed on every legal turn. The strategy is independent of the
order in which the elements of an offer are listed.

These are computability statements, not running-time bounds.

This is a second check with Lean's kernel, not a cross-prover check or an
independent mathematical referee's certification of the definitions.
