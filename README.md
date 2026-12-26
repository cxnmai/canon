# Canon

Canon is a language for writing down arguments and checking them.

> [!WARNING]
> Canon is in early development. The language and its output may change without notice, and there will be bugs. Don't rely on it for anything important yet.

You write an argument as short formulas, and Canon reads it back in plain English so you can see it says what you meant. Then it checks each conclusion:

- If it follows, Canon shows exactly which premises it rests on.
- If it doesn't, Canon shows a counterexample and what would close the gap.

Canon also handles presumptions and objections, ambiguous wording, duties, numbers, and chances. It never decides whether your premises are true; just whether given them your argument works.

## For example

Every citizen votes, and Dana votes. Is Dana a citizen? `vote.cn`:

```
'person dana: Dana
'person -> bool citizen: is a citizen
'person -> bool voter: votes
prem Rule: every p. citizen p => voter p
prem Dana: voter dana
clm Citizen: citizen dana
```

```
$ canon check --why vote.cn
Citizen  does not follow  Dana is a citizen.   ✗ expected to follow (clm)
  Every premise can be true while it is false, for example if:
    Dana is not a citizen and votes.

vote.cn: some expectations failed.
```

## Download the Linux CLI

For x86-64 Linux, open a successful [CI run](https://github.com/cxnmai/canon/actions/workflows/ci.yml?query=branch%3Amain+event%3Apush)
for the desired commit on `main`. Download the artifact named
`canon-linux-x86_64-<commit>` and unzip it. Check that `canon.rev` matches
the full commit you selected, then run these commands inside the directory.

```sh
sha256sum -c canon.sha256
chmod +x canon
./canon docs start
```

The static musl binary needs no Rust installation. Artifacts expire after
90 days. Use a source build for older commits or other platforms.

## Build from source

Canon is written in Rust. Install Rust with [rustup](https://rustup.rs); the repository pins the stable toolchain, so `cargo` picks the right version.

```sh
git clone https://github.com/cxnmai/canon.git
cd canon
cargo build --release
```

The binary is `target/release/canon`. To put `canon` on your `PATH` instead:

```sh
cargo install --path crates/canon-cli
```

## Documentation

All documentation is contained within the CLI. Use or point your agent at `canon --help` to navigate it.

[FEATURES.md](FEATURES.md) lists what Canon can't do yet and what would help most.

## License

Canon is released under the [MIT License](LICENSE).
