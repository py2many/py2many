//! ```cargo
//! [package]
//! edition = "2021"
//! [dependencies]
//! anyhow = "*"
//! ```

#![allow(clippy::assertions_on_constants)]
#![allow(clippy::bool_comparison)]
#![allow(clippy::collapsible_else_if)]
#![allow(clippy::comparison_to_empty)]
#![allow(clippy::double_parens)] // https://github.com/adsharma/py2many/issues/17
#![allow(clippy::eq_op)]
#![allow(clippy::let_with_type_underscore)]
#![allow(clippy::map_identity)]
#![allow(clippy::needless_return)]
#![allow(clippy::nonminimal_bool)]
#![allow(clippy::partialeq_to_none)]
#![allow(clippy::print_literal)]
#![allow(clippy::ptr_arg)]
#![allow(clippy::redundant_static_lifetimes)] // https://github.com/adsharma/py2many/issues/266
#![allow(clippy::unnecessary_cast)]
#![allow(clippy::upper_case_acronyms)]
#![allow(clippy::useless_vec)]
#![allow(non_camel_case_types)]
#![allow(non_snake_case)]
#![allow(non_upper_case_globals)]
#![allow(unused_imports)]
#![allow(unused_mut)]
#![allow(unused_parens)]

extern crate anyhow;
use anyhow::Result;

pub fn in_range(low: i32, x: i32, high: i32) -> bool {
    return (low < x && x < high);
}

pub fn main() -> Result<()> {
    let a: i32 = 1;
    let b: i32 = 5;
    let c: i32 = 10;
    if (a < b && b < c) {
        println!("{}", "b is between a and c");
    }
    if !(a < c && c < b) {
        println!("{}", "c is not between a and b");
    }
    if (a < b && b < c && c < 20) {
        println!("{}", "increasing");
    }
    if (c < b && b < a) || (a < b && b <= 5) {
        println!("{}", "either");
    }
    if in_range(1, 10, 10) {
        println!("{}", "10 is in range");
    } else {
        println!("{}", "10 is not in range");
    }
    if in_range(1, 5, 10) {
        println!("{}", "5 is in range");
    }
    let mut i: i32 = 1;
    while (a <= i && i < b) {
        i += 1;
    }
    println!("{}", i);
    Ok(())
}
