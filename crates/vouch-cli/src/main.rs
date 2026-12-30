use std::io::Write;

fn main() {
    let outcome = vouch_cli::run_from_iter(std::env::args_os());
    if !outcome.stdout.is_empty() {
        let _ = std::io::stdout().write_all(outcome.stdout.as_bytes());
    }
    if !outcome.stderr.is_empty() {
        let _ = std::io::stderr().write_all(outcome.stderr.as_bytes());
    }
    std::process::exit(outcome.exit_code);
}
